"""Scan a declared set of Eurostat report comparisons. Does not infer crowding."""
import calendar
from collections import Counter
import csv
from fractions import Fraction as F
from itertools import chain
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = HERE / "eu27.csv"
MONTHS = [f"M{m:02d}" for m in range(1, 13)]


def read(path=DATA):
    db, names = {}, {}
    with path.open(encoding="utf-8", newline="") as f:
        for row in csv.DictReader(f):
            geo = row["geo"]
            names[geo] = row["label"]
            key = geo, int(row["year"]), row["residence"]
            if key in db:
                raise ValueError(f"Duplicate series {key}")
            nums = tuple(int(row[k]) if row[k] else None for k in MONTHS)
            val = (row["flags"] or not row["TOTAL"] or None in nums
                   or min(nums) < 0 or sum(nums) <= 0 or sum(nums) != int(row["TOTAL"]))
            db[key] = None if val else nums
    return db, names


def top(row, h=2):
    if not 1 <= h <= len(row) or min(row) < 0 or sum(row) <= 0:
        raise ValueError("Expected nonnegative monthly totals, positive mass and a valid rank")
    return F(sum(sorted(row, reverse=True)[:h]), sum(row))


def gini(row):
    return F(sum(abs(x-y) for x in row for y in row), 2*len(row)*sum(row))


def hhi(row):
    return sum(F(v, sum(row))**2 for v in row)


def daily(row, year):
    return tuple(F(n, calendar.monthrange(year, j)[1]) for j, n in enumerate(row, 1))


def aggregate(rows):
    return tuple(sum(c) for c in zip(*rows, strict=True))


def prepare(db, parent, members, year, mode, residence="TOTAL"):
    def get(g, r):
        return db.get((g, year, r))
    a = get(parent, residence)
    kids = tuple(get(parent, g) if mode == "origin" else get(g, residence) for g in members)
    if not a or len(kids) < 2 or None in kids or aggregate(kids) != a:
        return None
    return (a, *kids)


def changes(pair, metric=top):
    return tuple(metric(b)-metric(a) for a, b in zip(*pair, strict=True))


def reversal(ds):
    return ds[0] < 0 and min(ds[1:]) > 0


def candidates(names, level):
    if level == "origin":
        for g in sorted(names):
            if len(g) == 4:
                yield g, ["DOM", "FOR"]
    else:
        parent_len, child_len = map(int, level)
        for g in sorted(names):
            if len(g) == parent_len:
                children = sorted(x for x in names if x.startswith(g) and len(x) == child_len)
                if len(children) >= 2:
                    yield g, children


def series(db, names, level):
    for g, kids in candidates(names, level):
        rows = {y: prepare(db, g, kids, y, level) for y in range(2020, 2026)}
        for y in range(2020, 2025):
            if rows[y] and rows[y+1]:
                yield g, kids, y, (rows[y], rows[y+1])


def pp(t):
    return round(100*float(t), 6)


def scenario(pair, start, end):
    prev, curr = pair
    w = [F(sum(row), sum(prev[0])) for row in prev[1:]]
    new = aggregate([tuple(wi*F(x, sum(r)) for x in r) for wi, r in zip(w, curr[1:])])
    out = {"top2": changes(pair), "top1": changes(pair, lambda r: top(r, 1)),
           "top3": changes(pair, lambda r: top(r, 3)), "gini": changes(pair, gini),
           "hhi": changes(pair, hhi),
           "daily_top2": changes([[daily(r, y) for r in rows] for rows, y in zip(pair, [start, end])])}
    return {"from": start, "to": end,
            "delta_x100": {k: list(map(pp, v)) for k, v in out.items()},
            "fixed_mix_total_pp": pp(top(new)-top(prev[0])),
            "strict": [k for k, v in out.items() if reversal(v)]}


def scan():
    db, names = read()
    results = {}
    for level in ("origin", "23", "24", "34", "45"):
        obs, examples = Counter(), []
        for g, kids, y, pair in series(db, names, level):
            obs["eligible"] += 1
            dif = changes(pair)
            if dif[0] < 0:
                obs["total_fell"] += 1
                if max(dif[1:]) > 0:
                    obs["some_rose"] += 1
                if reversal(dif):
                    obs["all_rose"] += 1
                    examples.append(dict(geo=g, name=names[g], groups=kids, **scenario(pair, y, y+1)))
        results[level] = {"counts": {s: obs[s] for s in ("eligible", "total_fell", "some_rose", "all_rose")},
                          "cases": examples}
    return results


if __name__ == "__main__":
    print(json.dumps(scan(), ensure_ascii=False, indent=2))
