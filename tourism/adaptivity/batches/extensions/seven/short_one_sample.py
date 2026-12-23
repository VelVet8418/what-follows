"""Check coded pass coverage against actual one-unit transfers.

These are regression samples for SHORT_ONE.md, separate from its proof.
SPDX-License-Identifier: MIT
"""

from collections import Counter, defaultdict
from itertools import combinations, product

from majority import PAIRS, S, T, mask
from one_slack import records
from short_one import larger_answers


def passed(c, u):
    p, q = c[-2:]
    triples = list(map(frozenset, combinations(S, 3)))
    ties = frozenset(i for i in S if c[i] == p)
    margin = {x: sum(c[i] for i in x) - u for x in triples}
    f = frozenset(x for x in triples if 0 <= margin[x] <= p)
    high = frozenset(x for x in f if margin[x] == p)
    near = frozenset(x for x in f if margin[x] == p - 1)
    low = f - high
    upper = frozenset(x for x in triples if margin[x] >= p)
    cross = [(x, k) for x in upper if ties - x for k in x if c[k] - margin[x] >= 2]

    def extra(add):
        larger_answers(add, f, low, high, ties, upper)

    out = defaultdict(set)
    for word, pairs, k, tag in records(f, low, high, ties, near, cross, extra):
        out[word, k, tag].add(pairs)
    return out


def candidates(c):
    """List a pass candidate once by its positive support, breaking ties by index."""
    for size in (1, 2, 3, 4):
        for positive in combinations(range(7), size):
            for j in positive if size == 4 else [None]:
                rest = [i for i in positive if i != j]
                domains = [range(1 + int(j is not None and i < j), c[i] + 1) for i in rest]
                for entries in product(*domains):
                    row = [0] * 7
                    if j is not None:
                        row[j] = 1
                    for i, v in zip(rest, entries):
                        row[i] = v
                    yield tuple(row)


def audit(c, stats):
    p, q = c[-2:]
    k = p + q - 1
    by_total = {}
    for x in candidates(c):
        y = tuple(a - b for a, b in zip(c, x))
        if sum(sorted(y)[:4]) > k:
            continue
        u = sum(x) - 1
        if u not in by_total:
            by_total[u] = passed(c, u)
        big = frozenset(i for i in T if x[i] >= 2)
        unit = frozenset(i for i in T if x[i] == 1)
        special = [i for i in big if y[i] >= p]
        assert len(special) <= 1
        i = special[0] if special else 6
        tag = None if i == 6 else "hi" if y[i] == p else big
        word = mask(big) | (mask(unit) << 7)
        if i < 6:
            word |= 1 << (7 + i)
        available = by_total[u][word, i, tag]
        assert available, (c, x, u, tag)
        stats["rows"] += 1
        stats["large marker"] += x[6] >= 2
        stats["above"] += i < 6 and y[i] > p
        used = 0
        for a in available:
            used |= a
        unsafe = 0
        for b, (v, w) in enumerate(PAIRS):
            if not (used >> b) & 1:
                continue
            for start, end in ((v, w), (w, v)):
                if x[start] and y[end]:
                    xx, yy = list(x), list(y)
                    xx[start] -= 1
                    xx[end] += 1
                    yy[start] += 1
                    yy[end] -= 1
                    stats["moves"] += 1
                    if sum(sorted(xx)[:4]) > 1 or sum(sorted(yy)[:4]) > k:
                        unsafe |= 1 << b
        assert any(not a & unsafe for a in available), (c, x, u, word, unsafe, available)


if __name__ == "__main__":
    stats = Counter()
    for p in (4, 5, 7):
        for q in sorted({2, p - 1}):
            for offsets in (
                (0, 0, 0, 0, 0),
                (5, 3, 2, 1, 0),
                (4, 4, 1, 1, 1),
                (2, 2, 2, 0, 0),
                (6, 2, 1, 0, 0),
            ):
                capacities = tuple(p + i for i in offsets) + (p, q)
                audit(capacities, stats)
    print(dict(stats))
