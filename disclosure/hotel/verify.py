"""Reproduce the Hilton case offline. Optional arguments are local 10-K HTML files."""
import json
import sys
from html.parser import HTMLParser
from pathlib import Path
from xml.etree import ElementTree as ET

YEARS = ("2024", "2025")


def check(ok, label):
    if not ok:
        raise ValueError(label)


def change(bounds):
    (a, b), (c, d) = bounds
    return [c - b, d - a]


def check_us(a, us, minimum=0):
    rest = [r - x for r, x in zip(a["consolidated"], us, strict=True)]
    check(min(us + rest) >= minimum and [sum(us), sum(rest)] == a["geography"],
          "Invalid geographic allocation")


def endpoints(a):
    rows = a["consolidated"]
    country = a["geography"][0]
    bounds = [max(0, rows[0] + country - a["total"]), min(rows[0], country)]
    for x in bounds:
        # Fill the remainder of the U.S. column in row order.
        us = [x]
        for r in rows[1:]:
            us.append(min(r, country - sum(us)))
        check_us(a, us)
    return bounds


def allocations(a, gaps):
    """Enumerate elimination magnitudes. Amortization is the row residual."""
    f, b, i = gaps
    for ef in range(f + 1):
        for eb in range(b + 1):
            ei = a["elimination_deduction"] - ef - eb
            if 0 <= ei <= i:
                yield ef, eb, ei


def verify(case):
    data, results = case["reported"], case["derived"]
    check(case["unit"] == "USD million" and case["years_ended"] ==
          [y + "-12-31" for y in YEARS], "Wrong unit or years")
    possible, us = [], {}
    for y in YEARS:
        a = data[y]
        rows, fees = a["consolidated"], a["segment_fees"]
        am, elim = a["amortization_deduction"], a["elimination_deduction"]
        check(len(rows) == 6 and len(fees) == 3 and len(a["geography"]) == 2, y)
        amounts = rows + fees + a["geography"] + [v for v in a.values() if not isinstance(v, list)]
        check(all(type(v) is int and v >= 0 for v in amounts), y)
        check(sum(rows) == sum(a["geography"]) == a["total"], y + " totals")
        check(sum(fees) == a["management_and_franchise"] and
              sum(fees) + rows[3] == a["segment_revenues"], y + " segments")
        check(a["segment_revenues"] - am + sum(rows[4:]) - elim == a["total"], y + " bridge")
        gaps = [s - c for s, c in zip(fees, rows[:3])]
        check(gaps == results["fee_differences"][y] and sum(gaps) == am + elim, y + " gaps")
        us[y] = endpoints(a)
        possible.append(list(allocations(a, gaps)))
        print(f"FY{y}: {a['total']:,} reconciled, U.S. fee bounds {us[y]}, fee gaps {gaps}")
    us["change"] = change(us.values())
    check(us == results["us_franchise_and_licensing"], "U.S. bounds")
    examples = case["synthetic_us_by_type"]
    for name, vector in examples.items():
        check_us(data[name[:4]], vector, 1)
    for name, delta in zip(("decrease", "tie", "increase"), (-100, 0, 100)):
        check(examples["2025_" + name][0] - examples["2024_reference"][0] == delta, name)
    print("U.S. fee change", us["change"], "with positive examples for -100, 0 and +100")

    def interval(row, policy=False, extra=False):
        bounds = []
        for y, options in zip(YEARS, possible):
            gap = results["fee_differences"][y][2]
            values = {p[row] for p in options if (not policy or p[2] == gap)
                      and (not extra or p[0] == 0)}
            bounds.append((min(values), max(values)))
        return change(bounds)

    claims = dict(incentive_margins=interval(2), incentive_policy=interval(2, True),
                  base_margins=interval(1), base_policy=interval(1, True),
                  base_policy_and_no_franchise_elimination=interval(1, True, True))
    check(claims == results["elimination_change"], "Elimination changes")
    # Two amounts per year, each within half a million of its display.
    incentive = [results["fee_differences"][y][2] for y in YEARS]
    outer = change([(max(0, d - 1), d + 1) for d in incentive])
    check(outer == results["rounded_incentive_change_outer"], "Rounding sensitivity")
    print("Rounded incentive change, outer bounds", outer)
    for name, bounds in claims.items():
        print(name, bounds)


class Filing(HTMLParser):
    """Retain XBRL elements inside the issuer's HTML wrapper."""
    def __init__(self, path):
        super().__init__()
        self.tree = ET.TreeBuilder()
        self.tree.start("root", {})
        self.feed(path.read_text(encoding="utf-8"))
        self.close()
        self.tree.end("root")
        self.nodes = {e.get("id"): e for e in self.tree.close().iter() if e.get("id")}

    def handle_starttag(self, tag, attrs):
        if tag.startswith(("ix:", "xbrli:", "xbrldi:")):
            self.tree.start(tag, dict(attrs))

    def handle_endtag(self, tag):
        if tag.startswith(("ix:", "xbrli:", "xbrldi:")):
            self.tree.end(tag)

    def handle_data(self, data):
        self.tree.data(data)


def facts(a, old):
    """Order matches numeric_ids in hilton.json. Negative bridge rows use magnitudes."""
    prod, seg, item = "srt:ProductOrServiceAxis", "us-gaap:StatementBusinessSegmentsAxis", "srt:ConsolidationItemsAxis"
    geo = "srt:StatementGeographicalAxis"
    rev = "us-gaap:RevenueFromContractWithCustomerExcludingAssessedTax"
    members = ["hlt:FranchiseandlicensingfeesMember", "us-gaap:ManagementServiceBaseMember",
               "us-gaap:ManagementServiceIncentiveMember", "us-gaap:HotelOwnedMember" if old else "hlt:OwnershipMember",
               "us-gaap:HotelOtherMember", "hlt:ReimbursementRevenueMember"]
    rows = a["consolidated"]
    for member, value in zip(members, rows):
        yield value, rev, {prod: member}
    yield a["total"], rev, {}
    yield a["amortization_deduction"], "us-gaap:AmortizationOfIntangibleAssets", {
        "us-gaap:IncomeStatementLocationAxis": "hlt:FranchiseAndLicensingFeesAndBaseAndOtherManagementFeesMember"}
    mgmt = "hlt:ManagementandFranchiseMember"
    for member, value in zip(members, a["segment_fees"]):
        yield value, rev, {prod: member, seg: mgmt}
    operating = {item: "us-gaap:OperatingSegmentsMember"}
    yield a["management_and_franchise"], rev, {**operating, seg: mgmt}
    yield rows[3], rev, {**operating, seg: "hlt:OwnershipMember"}
    yield a["segment_revenues"], rev, operating
    recon = {item: "us-gaap:MaterialReconcilingItemsMember"}
    yield a["amortization_deduction"], "us-gaap:AmortizationOfAcquisitionCosts", recon
    yield rows[4], rev, {**recon, prod: members[4]}
    yield rows[5], rev, {**recon, prod: "hlt:ReimbursementrevenuedirectMember" if old else members[5]}
    yield a["elimination_deduction"], rev, {item: "us-gaap:IntersegmentEliminationMember"}
    yield a["total"], rev, {}
    yield a["geography"][0], "us-gaap:Revenues", {geo: "country:US"}
    yield a["geography"][1], "us-gaap:Revenues", {geo: "hlt:TotalofAllOtherCountriesMember" if old else "us-gaap:NonUsMember"}
    yield a["total"], "us-gaap:Revenues", {}


def verify_filing(case, path):
    nodes = Filing(path).nodes
    year = nodes["f-33"].text.strip()
    filing = case["filings"][year]
    check(case["cik"] == "0001585689" and nodes["usd"].findtext("xbrli:measure") == "iso4217:USD", "Issuer/unit")
    policy = " ".join("".join(nodes[filing["policy_id"]].itertext()).split())
    check(case["policy_excerpt"] in policy, "Note 2 excerpt")
    count = 0
    for offset, y in enumerate(reversed(YEARS[:YEARS.index(year) + 1])):
        expected = facts(case["reported"][y], year == "2024")
        for n, (value, tag, dims) in zip(filing["numeric_ids"], expected, strict=True):
            key = f"f-{n + offset}"
            e = nodes[key]
            ctx = nodes[e.get("contextref")]
            actual = {m.get("dimension"): m.text for m in ctx.iter("xbrldi:explicitmember")}
            check(e.tag == "ix:nonfraction" and e.get("name") == tag and actual == dims, key)
            for field, target in [("identifier", case["cik"]), ("startdate", y + "-01-01"), ("enddate", y + "-12-31")]:
                check([m.text for m in ctx.iter("xbrli:" + field)] == [target], key)
            check(e.get("unitref") == "usd" and e.get("scale") == "6" and e.get("decimals") == "-6"
                  and e.get("sign") is None and e.text.strip() == f"{value:,}", key)
            count += 1
    print(f"FY{year} filing matched {count} numeric facts and the Note 2 excerpt.")


if __name__ == "__main__":
    case = json.loads(Path(__file__).with_name("hilton.json").read_text(encoding="utf-8"))
    verify(case)
    for filename in sys.argv[1:]:
        verify_filing(case, Path(filename))
