"""Unequal minima p > q >= 2 and first slack one, for p >= 4.

See SHORT_ONE.md. The remaining (p,q)=(3,2) uses small_one.py.
SPDX-License-Identifier: MIT
"""

from collections import Counter
from itertools import combinations

from majority import PAIRS, S, mask, safe
from one import probe_fast
from one_slack import plans, retained


def larger_answers(add, f, low, high, ties, upper):
    """Supply a superset of the passes with x[6] >= 2."""
    for pair in combinations(S, 2):
        a = frozenset(pair)
        outside = S - a
        if any(a | {i} not in f | upper for i in outside):
            continue
        m = max(outside)
        if a | {m} not in f:
            continue
        loose = a | {m} in low
        x = a | {6}
        tied = {i for i in outside if a | {i} in high}
        for j in outside:
            if not loose and j not in tied:
                continue
            pairs = safe(x, j, loose, frozenset())
            if not loose:
                pairs |= mask(i for i, ab in enumerate(PAIRS) if set(ab) <= tied)
            add(x, {j}, pairs)
            if not loose and m in ties:
                for k in a & ties:
                    add(x - {k}, {k, j}, pairs)
        add(x, set(), safe(x, m, loose, frozenset()))


def mandatory(f, high, near, ties):
    states = {(x, 6) for x in f}
    for x in high | near:
        for m in x & ties:
            states.add((x - {m} | {6}, m))
    return frozenset(states)


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")
    counts = Counter()
    for f, low, high, ties, near, cross, upper in retained(counts, larger=True):

        def extra(add):
            larger_answers(add, f, low, high, ties, upper)

        if plans(f, low, high, ties, near, cross, extra):
            continue
        counts["special"] += 1
        states = mandatory(f, high, near, ties)
        counts["states"] += len(states)
        assert not probe_fast(states, frozenset()), (states, f, ties)
    print(dict(counts))
    print("exceptions 0")


if __name__ == "__main__":
    main()
