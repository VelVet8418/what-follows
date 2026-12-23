"""Exact row counts without listing the ledgers, including for large b.

See LADDER.md. Python 3.10+, standard library. SPDX-License-Identifier: MIT
"""

import argparse
from collections import Counter
import csv
from functools import cache
from itertools import combinations, product
from math import comb
from pathlib import Path

from ladder_intervals import DATA, FAMILIES, columns, cutoff, normalize, table

FIELDS = "b j H I R U V passing feasible".split()


def total(c, r):
    """Inclusion-exclusion on the upper bounds of a bounded composition."""
    n = len(c)
    return sum(
        (-1) ** k * comb(r - excess + n - 1, n - 1)
        for k in range(n + 1)
        for selected in combinations(c, k)
        if (excess := sum(selected) + k) <= r
    )


@cache
def formula(slack, s, tied):
    """Collect the nonzero signed terms before substituting b and j."""
    j0 = 3 if tied else 4 + s
    base = max(8, j0 + 4)
    c = columns(base, j0, s)
    size = 6 if tied else 7
    last = tuple(cutoff(w, base, slack) if i < size else w for i, w in enumerate(c))
    terms = Counter()
    for x in product(*(range(k + 1) for k in last)):
        if sum(sorted(x)[:6]) > slack:
            continue
        if sum(sorted(base - c[i] + x[i] for i in range(6))[:3]) > 3:
            continue
        free = [i for i in range(size) if x[i] == last[i]]
        n = len(free)
        assert n <= 3 and all(x[i] > slack for i in free)
        for k in range(n + 1):
            for chosen in combinations(free, k):
                heads = sum(i < 6 for i in chosen)
                uses_j = int(6 in chosen)
                constant = sum(x) + sum(1 - x[i] - (base - c[i] if i < 6 else 0) for i in chosen)
                terms[n, heads, uses_j, constant] += (-1) ** k
    return [(key, value) for key, value in sorted(terms.items()) if value]


def passing(b, j, slack, s):
    r = 2 * b - 2 + s + slack
    count = 0
    for (n, k, g, d), sign in formula(slack, s, j == 3):
        residual = r - k * b - g * j - d
        if residual >= 0:
            count += sign * (comb(residual + n - 1, n - 1) if n else int(residual == 0))
    return count


def sizes(b, j, slack, s):
    normalize(b, j, slack, s)
    c = columns(b, j, s)
    u = 2 * b - 2 + s
    r = u + slack
    return (b, j, 3 + s, 2 + s, r, u, 3 * b - 3, passing(b, j, slack, s), total(c, r))


def build():
    rows = []
    for b, j, h, i, r, u, v, *_ in table():
        row = sizes(b, j, r - u, h - 3)
        assert row[:7] == (b, j, h, i, r, u, v) and 0 < row[-2] < row[-1]
        rows.append(row)
    by_key = {row[:7]: row[-2:] for row in rows}
    with (DATA / "round-ladder.csv").open(encoding="utf8", newline="") as stream:
        sample = list(csv.DictReader(stream))
    assert len(sample) == 144
    for item in sample:
        c = tuple(map(int, item["capacities"].split()))
        key = c[0], *c[6:], *(int(item[k]) for k in ("R", "U", "V"))
        assert by_key[key] == (int(item["passing"]), int(item["feasible"]))
    return rows


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case", type=int, nargs=4, metavar=("B", "J", "H", "SLACK"))
    parser.add_argument("--export", type=Path)
    args = parser.parse_args()
    if args.case:
        b, j, h, slack = args.case
        s = h - 3
        if (
            (slack, s, j == 3) not in FAMILIES
            or b < 8
            or j < 3 + s
            or j > b - 4
            or (j != 3 and j < 4 + s)
        ):
            parser.error("Choose one of the five parameter ranges in LADDER.md.")
        small = normalize(b, j, slack, s)
        print(dict(zip(FIELDS, sizes(b, j, slack, s), strict=True)))
        print("Game representative b, j", small)
        return
    rows = build()
    print("signed term counts", [len(formula(*f)) for f in FAMILIES])
    print("passing", sum(row[-2] for row in rows), "feasible", sum(row[-1] for row in rows))
    if args.export:
        with args.export.open("x", encoding="utf8", newline="") as stream:
            writer = csv.writer(stream, lineterminator="\n")
            writer.writerow(FIELDS)
            writer.writerows(rows)
    else:
        with (DATA / "ladder-counts.csv").open(encoding="utf8", newline="") as stream:
            reader = csv.reader(stream)
            assert next(reader) == FIELDS
            assert list(reader) == [list(map(str, row)) for row in rows]
    print("PASS", len(rows), "counts and", 144, "comparisons against direct replay")


if __name__ == "__main__":
    main()
