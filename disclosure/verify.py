"""Check Apple net sales examples with integer arithmetic and optional local SEC filings."""

import argparse
import json
from fractions import Fraction
from math import ceil, floor
from pathlib import Path
from xml.etree import ElementTree as ET


PRODUCTS = ["iPhone", "Mac", "iPad", "Wearables, Home and Accessories", "Services"]
SEGMENTS = ["Americas", "Europe", "Greater China", "Japan", "Rest of Asia Pacific"]
# Each tuple gives the product rows that increased in the corresponding segment.
# This leaves out the direction of Greater China iPhone sales.
INCREASES = [(0, 4), (4, 0, 1), (1,), (0, 4, 2), (0, 4, 1)]
PHONE, CHINA = 0, 2
YEARS = ("2024", "2025")
INDICES = range(5)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique_object(items):
    result = {}
    for key, value in items:
        require(key not in result, f"Duplicate key {key!r}")
        result[key] = value
    return result


def vector(row):
    return (isinstance(row, list) and len(row) == 5
            and all(type(x) is int and x >= 0 for x in row))


def check_table(table, a, label):
    require(isinstance(table, list) and len(table) == 5 and all(map(vector, table)),
            f"{label} must contain five rows of five nonnegative integers")
    require(list(map(sum, table)) == a["products"], f"{label} has incorrect product totals")
    require(list(map(sum, zip(*table))) == a["segments"], f"{label} has incorrect segment totals")


def cell_bounds(a):
    r, c = a["products"][PHONE], a["segments"][CHINA]
    return max(0, r + c - a["total"]), min(r, c)


def premium_bounds(a, ceiling):
    """Return integer target limits when the share premium is 2 to ceiling points."""
    p = Fraction(a["products"][PHONE], a["total"])
    c = a["segments"][CHINA]
    return ceil(c * (p + Fraction(2, 100))), floor(c * (p + Fraction(ceiling, 100)))


def check_mix(table, a, ceiling, label):
    for i, row in enumerate(table):
        global_share = Fraction(a["products"][i], a["total"])
        for j, value in enumerate(row):
            local_share = Fraction(value, a["segments"][j])
            gap = 100 * (local_share - global_share)
            ok = (2 <= gap <= ceiling) if (i, j) == (PHONE, CHINA) else abs(gap) <= 2
            require(value > 0 and ok, f"{label} violates the mix test at {i}, {j}")
    target = Fraction(table[PHONE][CHINA], a["segments"][CHINA])
    require(all(Fraction(table[PHONE][j], a["segments"][j]) < target
                for j in INDICES if j != CHINA), f"{label} fails the regional share comparison")


def check_pair(pair, annual, directions, ceiling, label):
    before, after = pair
    for year, table in zip(YEARS, pair):
        check_table(table, annual[year], f"{label} FY{year}")
        if ceiling is not None:
            check_mix(table, annual[year], ceiling, f"{label} FY{year}")
    if directions:
        for j, rows in enumerate(INCREASES):
            for i in rows:
                require(after[i][j] > before[i][j],
                        f"{label} needs an increase in {PRODUCTS[i]} for {SEGMENTS[j]}")
    return after[PHONE][CHINA] - before[PHONE][CHINA]


def exchange(table, delta):
    """Change the target by delta while preserving both sets of sums."""
    result = [row[:] for row in table]
    for i, j, sign in [(0, 2, 1), (0, 0, -1), (3, 2, -1), (3, 0, 1)]:
        result[i][j] += sign * delta
    return result


def verify_case(case):
    require(case["products"] == PRODUCTS and case["segments"] == SEGMENTS, "Unexpected axes")
    require(case["target"] == dict(product="iPhone", segment="Greater China",
                                   before="2024", after="2025"), "Unexpected target")
    require(case["unit"] == "USD million" and case["measure"] == "net sales", "Unexpected measure")
    retained = [[PRODUCTS[i], SEGMENTS[j]] for j, rows in enumerate(INCREASES) for i in rows]
    require(case["other_increases"] == retained, "Directional assumptions changed")
    annual, tables = case["annual"], case["synthetic_tables"]
    require(set(annual) == {"2023", "2024", "2025", "2026"}, "Unexpected years")
    for year, a in annual.items():
        require(type(a["total"]) is int and a["total"] > 0, f"Invalid total for FY{year}")
        for axis in ("products", "segments"):
            require(vector(a[axis]) and min(a[axis]) > 0 and sum(a[axis]) == a["total"],
                    f"Invalid {axis} for FY{year}")
    for label, table in tables.items():
        check_table(table, annual[label[:4]], label)
    for year, a in annual.items():
        for suffix, value in zip(("min", "max"), cell_bounds(a)):
            require(tables[year + "_" + suffix][PHONE][CHINA] == value,
                    f"Missing endpoint for FY{year} {suffix}")
    print(f"Checked {len(tables)} full integer tables and 8 annual endpoints.")

    before, after = (annual[y] for y in YEARS)
    lo0, hi0 = cell_bounds(before)
    lo1, hi1 = cell_bounds(after)
    simple = [lo1 - hi0, hi1 - lo0]
    # The other four regions each gain at least one integer unit of iPhone sales.
    other_max = after["products"][PHONE] - before["products"][PHONE] - 4
    directed = [simple[0], min(simple[1], other_max)]
    expected = {"tables_only": (simple, None), "other_directions": (directed, None)}
    for cap in (6, 5):
        lo0, hi0 = premium_bounds(before, cap)
        lo1, hi1 = premium_bounds(after, cap)
        limits = [max(directed[0], lo1 - hi0), min(directed[1], hi1 - lo0)]
        expected[f"premium_2_to_{cap}"] = (limits, cap)
    require(set(case["claims"]) == set(expected), "Unexpected list of claims")
    for name, (limits, cap) in expected.items():
        claim = case["claims"][name]
        require(claim["bounds"] == limits and all(type(v) is int for v in claim["bounds"]),
                f"{name} has incorrect outer bounds")
        for key, endpoint in zip(("lower", "upper"), limits):
            pair = [tables[k] for k in claim[key]]
            value = check_pair(pair, annual, name != "tables_only", cap, name)
            require(value == endpoint, f"{name} {key} endpoint was not attained")
        print(f"{name:20} [{limits[0]:+d}, {limits[1]:+d}] both endpoints attained")

    examples = {"decrease": -2000, "unchanged": 0, "increase": 250}
    require(set(case["examples"]) == set(examples), "Missing example")
    for name, delta in examples.items():
        pair = [tables[k] for k in case["examples"][name]]
        require(pair == [tables["2024_base"], exchange(tables["2025_flat"], delta)],
                f"{name} must use the stated four-cell exchange")
        require(check_pair(pair, annual, True, 6, name) == delta, f"{name} has the wrong change")
    print("All 3 positive examples preserve the other 12 directions and the 2-6 point test.")

    # The smallest permissible FY2024 target fixes necessary caps for a tie and a rise.
    minimum = premium_bounds(before, 6)[0]
    share = Fraction(after["products"][PHONE], after["total"])
    flat = tables["2025_flat"]
    for delta in (0, 1):
        target = minimum + delta
        cap = 100 * (Fraction(target, after["segments"][CHINA]) - share)
        pair = [tables["2024_floor"], exchange(flat, target - flat[PHONE][CHINA])]
        require(check_pair(pair, annual, True, cap, "threshold") == delta, "Invalid threshold")
        print(f"Minimum cap for a change of {delta:+d} is {cap} percentage points.")


# This optional source check targets the three specific SEC inline XBRL documents.
NS = {"ix": "http://www.xbrl.org/2013/inlineXBRL",
      "x": "http://www.xbrl.org/2003/instance", "d": "http://xbrl.org/2006/xbrldi"}
REVENUE = "us-gaap:RevenueFromContractWithCustomerExcludingAssessedTax"
PRODUCT_AXIS = "srt:ProductOrServiceAxis"
SEGMENT_AXIS = "us-gaap:StatementBusinessSegmentsAxis"
PRODUCT_MEMBERS = ["aapl:IPhoneMember", "aapl:MacMember", "aapl:IPadMember",
                   "aapl:WearablesHomeandAccessoriesMember", "us-gaap:ServiceMember"]
SEGMENT_MEMBERS = ["aapl:" + s.replace(" ", "").replace("of", "Of") + "SegmentMember"
                   for s in SEGMENTS]


def dimensions(context):
    return {(m.get("dimension"), m.text) for m in context.findall(".//d:explicitMember", NS)}


def verify_filing(case, path):
    root = ET.parse(path).getroot()
    year = root.findtext(".//ix:nonNumeric[@name='dei:DocumentFiscalYearFocus']", namespaces=NS)
    require(year in case["filings"], "Expected Apple's FY2024, FY2025 or FY2026 10-K")
    filing = case["filings"][year]
    contexts = {e.get("id"): e for e in root.findall(".//x:context", NS)}
    units = {e.get("id"): e.findtext("x:measure", namespaces=NS) for e in root.findall(".//x:unit", NS)}
    facts = {e.get("id"): e for e in root.findall(".//ix:nonFraction", NS) if e.get("name") == REVENUE}
    for e in facts.values():
        axes = {axis for axis, _ in dimensions(contexts[e.get("contextRef")])}
        require(not {PRODUCT_AXIS, SEGMENT_AXIS} <= axes,
                "Found a revenue fact using both target axes. Review the evidence.")
    count = 0
    for y, refs in filing["facts"].items():
        a = case["annual"][y]
        wanted = [(refs["total"], a["total"], set())]
        for i in INDICES:
            product = {(PRODUCT_AXIS, PRODUCT_MEMBERS[i])}
            segment = {(SEGMENT_AXIS, SEGMENT_MEMBERS[i])}
            if year != "2024":
                segment.add(("srt:ConsolidationItemsAxis", "us-gaap:OperatingSegmentsMember"))
            wanted.append((refs["products"][i], a["products"][i], product))
            wanted.append((refs["segments"][i], a["segments"][i], segment))
        for fact_id, value, members in wanted:
            e = facts[fact_id]
            ctx = contexts[e.get("contextRef")]
            require(ctx.findtext(".//x:identifier", namespaces=NS) == "0000320193", fact_id)
            require(ctx.findtext(".//x:startDate", namespaces=NS) == a["start"], fact_id)
            require(ctx.findtext(".//x:endDate", namespaces=NS) == a["end"], fact_id)
            require(dimensions(ctx) == members, f"Wrong dimension at {fact_id}")
            require(units[e.get("unitRef")] == "iso4217:USD" and e.get("scale") == "6"
                    and e.get("decimals") == "-6" and e.get("sign") is None, fact_id)
            require(e.text.strip() == f"{value:,}", f"Value mismatch at {fact_id}")
            count += 1
    text = " ".join("".join(root.itertext()).split())
    require("iPhone revenue represented a moderately higher proportion of net sales." in text,
            "Qualitative share language missing")
    if year == "2025":
        require(case["held_out"]["sentence"] in text, "Held-out sentence missing")
    print(f"FY{year} filing matched {count} facts and the specified narrative checks.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("filings", nargs="*", type=Path, help="Optional original SEC inline XBRL files")
    args = parser.parse_args()
    with Path(__file__).with_name("apple.json").open(encoding="utf-8") as stream:
        case = json.load(stream, object_pairs_hook=unique_object)
    verify_case(case)
    for path in args.filings:
        verify_filing(case, path)


if __name__ == "__main__":
    main()
