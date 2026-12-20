"""Independent offline audit of residence-group comparisons. Python 3.10+."""
import argparse
import calendar
from collections import Counter, defaultdict
import csv
from fractions import Fraction as Q
import hashlib
import io
from itertools import permutations, product
import json
from math import ceil
from pathlib import Path

HERE = Path(__file__).resolve().parent
EU = set("AT BE BG CY CZ DE DK EE EL ES FI FR HR HU IE IT LT LU LV MT NL PL PT RO SE SI SK".split())
RES = ("TOTAL", "DOM", "FOR")
PERIODS = ["TOTAL"] + [f"M{i:02}" for i in range(1, 13)]
ESTIMATES = {p + "=e" for p in PERIODS}
HEADER = ["geo", "label", "year", "residence", *PERIODS, "flags"]
YEARS = range(2020, 2026)
MEASURES = ("top2", "top1", "top3", "adjacent2", "daily2", "gini", "hhi",
            "fixed_first", "fixed_last")
FAIL = ("absent_row", "flagged", "missing_value", "invalid_count",
        "annual_gap", "monthly_gap")
BASE = frozenset(FAIL)
FLOORS = ("0.01", "0.05", "0.10", "0.25")


def project(blob):
    # Decode the entire sparse cube in storage order, independently of source.py.
    cube = json.loads(blob)
    dims = cube["id"]
    wanted = {"freq": "A", "unit": "NR", "nace_r2": "I551-I553"}
    if (cube["extension"]["id"] != "TOUR_OCC_NIN2M" or
            set(dims) != set(wanted) | {"time", "geo", "month", "c_resid"}):
        raise ValueError("Unexpected dataset or dimensions")
    axes = []
    for dim, size in zip(dims, cube["size"], strict=True):
        index = cube["dimension"][dim]["category"]["index"]
        if sorted(index.values()) != list(range(size)):
            raise ValueError(f"Invalid axis {dim}")
        axes.append(sorted(index, key=index.get))
    names = cube["dimension"]["geo"]["category"]["label"]
    rows = defaultdict(dict)
    status = cube.get("status", {})
    for pos, coord in enumerate(product(*axes)):
        val, flag = cube["value"].get(str(pos)), status.get(str(pos), "")
        if val is None and not flag:
            continue
        point = dict(zip(dims, coord))
        g, y, r, m = (point[k] for k in ("geo", "time", "c_resid", "month"))
        if (g[:2] in EU and 2 <= len(g) <= 5 and int(y) in YEARS and
                r in RES and m in PERIODS and all(point[k] == v for k, v in wanted.items())):
            rows[g, int(y), r][m] = (val, flag)
    result = {}
    for key, record in rows.items():
        values = tuple(record.get(p, (None, ""))[0] for p in PERIODS)
        flags = "|".join(p + "=" + record[p][1] for p in PERIODS if p in record and record[p][1])
        result[key] = (names[key[0]], values, flags)
    return result


def read(path):
    rows = {}
    with path.open(encoding="utf-8-sig", newline="") as f:
        reader = csv.reader(f)
        if next(reader) != HEADER:
            raise ValueError("Unexpected columns")
        for row in reader:
            if len(row) != len(HEADER):
                raise ValueError(f"Bad row {reader.line_num}")
            g, name, year, residence, *values, flags = row
            key = g, int(year), residence
            if g[:2] not in EU or int(year) not in YEARS or residence not in RES or key in rows:
                raise ValueError(f"Unexpected or duplicate {key}")
            rows[key] = (name, tuple(int(x) if x else None for x in values), flags)
    return rows


def diagnose(records):
    issues = set()
    if any(row is None for row in records):
        issues.add("absent_row")
    for record in records:
        if record is None:
            continue
        _, values, flags = record
        annual, *months = values
        if flags:
            issues.add("flagged")
            # A confidentiality code contains a pipe itself, e.g. M07=|C.
            if not set(flags.split("|")) <= ESTIMATES:
                issues.add("nonestimate_flag")
        if None in values:
            issues.add("missing_value")
        if None in months:
            issues.add("missing_month")
        else:
            if min(months) < 0 or sum(months) <= 0:
                issues.add("invalid_count")
            if annual is not None and annual != sum(months):
                issues.add("annual_gap")
    if "absent_row" not in issues:
        for t, d, f in zip(*(row[1][1:] for row in records)):
            if None not in (t, d, f) and t != d + f:
                issues.add("monthly_gap")
    return issues


def top(row, n=2):
    return Q(sum(sorted(row)[-n:]), sum(row))


def score(row, year, measure):
    if measure.startswith("top"):
        return top(row, int(measure[-1]))
    if measure == "adjacent2":
        return Q(max(a + b for a, b in zip(row, row[1:])), sum(row))
    if measure == "daily2":
        return top([Q(x, calendar.monthrange(year, m)[1]) for m, x in enumerate(row, 1)])
    if measure == "gini":
        return Q(sum(abs(x - y) for x in row for y in row), 24 * sum(row))
    if measure == "hhi":
        return Q(sum(x * x for x in row), sum(row) ** 2)
    raise ValueError(measure)


def changes(rows, year, measure):
    before, after = rows
    if measure.startswith("fixed_"):
        ref = before if measure == "fixed_first" else after
        w = Q(sum(ref[1]), sum(ref[0]))

        def profile(table):
            _, dom, foreign = table
            a, b = w / sum(dom), (1 - w) / sum(foreign)
            return top(tuple(a * d + b * f for d, f in zip(dom, foreign))), top(dom), top(foreign)

        return tuple(y - x for x, y in zip(profile(before), profile(after)))
    return tuple(score(y, year + 1, measure) - score(x, year, measure)
                 for x, y in zip(before, after))


def transfer(pair, y, d):
    """Try to attain a general lower bound on nights shifted within group and year."""
    lower = min(ceil(abs(delta) * sum(row)) for table in pair for delta, row in zip(d, table))
    moves = sorted(permutations(range(12), 2), key=lambda ij: abs(ij[0] - ij[1]))
    for src, dst in moves:
        for t, r in product((0, 1), (1, 2)):
            if pair[t][r][src] < lower:
                continue
            revised = [[list(row) for row in table] for table in pair]
            for i in (0, r):
                revised[t][i][src] -= lower
                revised[t][i][dst] += lower
            v = changes(revised, y, "top2")
            if v[0] >= 0 or min(v[1:]) <= 0:
                return [lower, y + t, RES[r], src + 1, dst + 1, *display(v)]
    # The bound need not be tight on other snapshots. No minimum claimed then.
    return [lower] + [""] * 7


def display(values):
    return [f"{float(100 * z):.8f}" for z in values]


def screen(db):
    names = {g: v[0] for (g, _, _), v in db.items() if len(g) == 4}
    slots = {}
    for g, y in product(sorted(names), range(2020, 2025)):
        rec = [[db.get((g, year, r)) for r in RES] for year in (y, y + 1)]
        issues = diagnose(rec[0]) | diagnose(rec[1])
        slots[g, y] = (issues, rec)
    eligible = {k for k, (issues, _) in slots.items() if not issues & BASE}
    balanced = {g for g, n in Counter(g for g, y in eligible).items() if n == 5}
    schemes = {
        "since_2022": lambda g, y, s: (g, y) in eligible and y >= 2022,
        "since_2023": lambda g, y, s: (g, y) in eligible and y >= 2023,
        "balanced": lambda g, y, s: g in balanced,
        "allow_estimates": lambda g, y, s: not s & (BASE - {"flagged"} | {"nonestimate_flag"}),
        "allow_flags": lambda g, y, s: not s & (BASE - {"flagged"}),
        "monthly_only": lambda g, y, s: not s & (BASE - {"annual_gap", "missing_value"} | {"missing_month"}),
        "nonadditive_only": lambda g, y, s: s & BASE == {"monthly_gap"},
    }
    variants = [*MEASURES, *schemes, *("floor_" + f for f in FLOORS)]
    counts, failed, overlaps = (defaultdict(Counter) for _ in range(3))
    perturbations = [["geo", "start", "lower_bound_nights", "witness_year", "group",
                      "from_month", "to_month", "revised_total_pp", "revised_dom_pp", "revised_for_pp"]]
    contrasts = [["geo", "start", "rule", "total_x100", "dom_x100", "for_x100"]]
    hits = {k: {} for k in variants}
    members = defaultdict(set)
    for (g, y), (issues, rec) in slots.items():
        first = next((f for f in FAIL if f in issues), "eligible")
        for region in ("ALL", g[:2]):
            failed[region][first] += 1
            overlaps[region].update(issues & BASE)
        selected = [k for k, test in schemes.items() if test(g, y, issues)]
        if (g, y) in eligible:
            selected += [*MEASURES, *("floor_" + f for f in FLOORS)]
        if not selected:
            continue
        pair = [[r[1][1:] for r in year] for year in rec]
        primary = changes(pair, y, "top2")
        is_case = (g, y) in eligible and primary[0] < 0 < min(primary[1:])
        if is_case:
            perturbations.append([g, y, *transfer(pair, y, primary)])
        for k in selected:
            d = changes(pair, y, k) if k in MEASURES and k != "top2" else primary
            if is_case and k in MEASURES:
                contrasts.append([g, y, k, *display(d)])
            floor = Q(k[6:]) / 100 if k.startswith("floor_") else 0
            members[k].add(g)
            counts[k]["n"] += 1
            if d[0] < -floor:
                counts[k]["down"] += 1
                if max(d[1:]) > floor:
                    counts[k]["some"] += 1
                if min(d[1:]) > floor:
                    hits[k][g, y] = d
    summary = [["rule", "codes", "pairs", "total_down", "some_up_given_down",
                "both_up_given_down", "also_primary", "new_vs_primary"]]
    detail = [["geo", "name", "start", "end", "rule", "total_x100", "dom_x100",
               "for_x100", "margin_x100"]]
    base = hits["top2"].keys()
    for k in variants:
        keys = hits[k].keys()
        summary.append([k, len(members[k]), counts[k]["n"], counts[k]["down"], counts[k]["some"],
                        len(keys), len(keys & base), len(keys - base)])
        for (g, y), d in hits[k].items():
            detail.append([g, names[g], y, y + 1, k, *display((*d, min(-d[0], *d[1:])))])
    flow = [["prefix", "codes", "slots", *FAIL, "eligible", "eligible_codes",
             *("any_" + f for f in FAIL)]]
    for c in ["ALL", *sorted(EU)]:
        n = sum(c == "ALL" or g.startswith(c) for g in names)
        e = sum(c == "ALL" or g.startswith(c) for g in members["top2"])
        flow.append([c, n, n * 5, *(failed[c][k] for k in (*FAIL, "eligible")), e,
                     *(overlaps[c][k] for k in FAIL)])
    return {"summary.csv": summary, "reversals.csv": detail, "coverage.csv": flow,
            "primary.csv": contrasts, "transfers.csv": perturbations}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--csv", type=Path, default=HERE.parent / "eu27.csv")
    parser.add_argument("--raw", type=Path, help="Also compare with a local JSON-stat snapshot")
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--write", type=Path, help="Write tables to a new directory")
    action.add_argument("--check", action="store_true", help="Verify the tables next to this script")
    args = parser.parse_args()
    db = read(args.csv)
    print("CSV", len(db), "rows, SHA256", hashlib.sha256(args.csv.read_bytes()).hexdigest())
    if args.raw:
        blob = args.raw.read_bytes()
        raw = project(blob)
        if db != raw:
            key = next(k for k in sorted(db.keys() | raw.keys()) if db.get(k) != raw.get(k))
            raise ValueError(f"CSV differs from JSON-stat at {key}")
        print("All rows match JSON-stat, SHA256", hashlib.sha256(blob).hexdigest())
        db = raw
    tables = screen(db)
    if args.write:
        args.write.mkdir(parents=True)
    for name, table in tables.items():
        buf = io.StringIO()
        csv.writer(buf, lineterminator="\n").writerows(table)
        result = buf.getvalue()
        if name == "summary.csv":
            print(result, end="")
        if args.write:
            (args.write / name).write_bytes(result.encode())
        if args.check and (HERE / name).read_text(encoding="utf-8") != result:
            raise ValueError(f"Changed output: {name}")
    if args.check:
        print("All saved tables match.")


if __name__ == "__main__":
    main()
