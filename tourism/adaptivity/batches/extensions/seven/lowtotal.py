# See LOWTOTAL.md. SPDX-License-Identifier: MIT
"""Finite implication for LOWTOTAL.md. Standard library only."""

from collections import Counter
from functools import cache
from itertools import combinations

T = frozenset(range(7))
TRIPLES = list(map(frozenset, combinations(range(7), 3)))
TOP = TRIPLES[0]


def ideals():
    out = {frozenset()}
    for x in TRIPLES:
        prev = {
            y for y in TRIPLES if y != x and all(i <= j for i, j in zip(sorted(y), sorted(x)))
        }
        out.update({f | {x} for f in out if prev <= f})
    return out


@cache
def probe(active, free):
    if not active:
        return True
    if len(free) == 3:
        return all(not y & free or free <= y for y in active)
    return any(ask(active, free, i) for i in free)


def ask(active, free, i):
    return all(
        probe(frozenset(y for y in active if (i in y) == side), free - {i})
        for side in (False, True)
    )


def plan(family, hard):
    for n in range(5):
        for first in map(frozenset, combinations(T, n)):
            pairs = list(map(frozenset, combinations(T - first, 2)))
            rows = {}
            for y in family:
                for j in (T - y) | {None}:
                    key = (y | {j}) & first
                    rows[key] = [
                        pair
                        for pair in rows.get(key, pairs)
                        if pair <= y
                        or (
                            not pair & y
                            and (not hard or y != TOP or (j is not None and j not in pair))
                        )
                    ]
            if all(rows.values()):
                return True
    return False


def main():
    counts = Counter()
    for family in ideals():
        counts["ideals"] += 1
        if not family:
            continue
        if probe(family, T):
            counts["easy"] += 1
            if not plan(family, False):
                raise AssertionError(family)
        if any(ask(family - {TOP}, T, i) for i in T - TOP):
            counts["one hard"] += 1
            if not plan(family, True):
                raise AssertionError(family)
    print(dict(counts))
    print("exceptions 0")


if __name__ == "__main__":
    main()
