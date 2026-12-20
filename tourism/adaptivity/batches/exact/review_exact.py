"""Check the rank-two proof plans by direct row enumeration, Python 3.10+."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement

import check_exact


def feasible(c, r):
    if not c:
        if not r:
            yield ()
        return
    for a in range(max(0, r - sum(c[1:])), min(r, c[0]) + 1):
        for tail in feasible(c[1:], r - a):
            yield (a,) + tail


def top(x, k):
    return sum(sorted(x)[-k:])


def partition(rows):
    """Bit sets of all feasible rows for each possible single answer."""
    bins = [{} for _ in rows[0]]
    for i, row in enumerate(rows):
        for q, value in enumerate(row):
            bins[q][value] = bins[q].get(value, 0) | (1 << i)
    return bins


def optima(rows, bins, yes):
    """No unit transfers, support enumeration, symmetry pruning or proof lists."""
    all_rows = (1 << len(rows)) - 1
    no = all_rows ^ yes
    columns = tuple(range(len(bins)))

    @lru_cache(None)
    def can(mask, budget):
        if not (mask & yes and mask & no):
            return True
        if not budget:
            return False
        for answers in bins:
            parts = [mask & b for b in answers.values() if mask & b]
            if len(parts) > 1 and all(can(p, budget - 1)
                                      for p in sorted(parts, key=int.bit_count, reverse=True)):
                return True
        return False

    d = next(t for t in range(len(columns)) if can(all_rows, t))
    can.cache_clear()
    passing = tuple(x for i, x in enumerate(rows) if yes >> i & 1)

    @lru_cache(None)
    def separates(x, query):
        # Does this complete set of questions distinguish x from *all* failures?
        collisions = no
        for j in query:
            collisions &= bins[j][x[j]]
            if not collisions:
                break
        return not collisions

    def can_batch(t):
        for size in range(t + 1):
            for first in combinations(columns, size):
                rest = [j for j in columns if j not in first]
                groups = {}
                for x in passing:
                    groups.setdefault(tuple(x[j] for j in first), []).append(x)
                for group in sorted(groups.values(), key=len, reverse=True):
                    if not any(all(separates(x, frozenset(first + second)) for x in group)
                               for second in combinations(rest, t - size)):
                        break
                else:
                    return True
        return False

    b = next(t for t in range(d, len(columns)) if can_batch(t))
    separates.cache_clear()
    return d, b


def replay(rows, yes, plans):
    """Replay on passing and failing rows, including immediate rejections."""
    (first,) = plans
    first_order = sorted(first)
    outcomes = {}
    largest = len(first)
    for i, x in enumerate(rows):
        reply = tuple(x[j] for j in first_order)
        follow = plans[first].get(reply, ())
        final = tuple(x[j] for j in sorted(follow))
        decision = (yes >> i) & 1
        assert reply in plans[first] or not decision
        assert outcomes.setdefault((reply, final), decision) == decision
        largest = max(largest, len(first) + len(follow))
    return largest


def examine(c, r, ranks, totals, equality=None):
    rows = tuple(feasible(c, r))
    bins = partition(rows)
    cache = {}
    for k, slacks in ranks.items():
        top_y = [top(tuple(a - b for a, b in zip(c, x)), k) for x in rows]
        for slack in slacks:
            v = top(c, k) - slack
            yes = sum(1 << i for i, x in enumerate(rows) if top(x, 2) >= r and top_y[i] >= v)
            if yes not in cache:
                cache[yes] = optima(rows, bins, yes)
                totals["decisions"] += 1
            d, b = cache[yes]
            plans = {}
            depth, worst = check_exact.verify(c, k, r, slack, Counter(), plans)
            tested = replay(rows, yes, plans)
            assert d == depth and d <= b <= tested == worst <= d + k // 2, (
                c, k, r, slack, d, b, depth, worst, tested)
            if equality is not None:
                assert (d, b) == equality
                print("family", k, "D", d, "B2", b, "rows", len(rows), flush=True)
            totals["settings"] += 1
            totals["replays"] += len(rows)
            totals["positive_gap"] += int(b > d)
            totals["plan_above_optimum"] += int(tested > b)


def main():
    if not __debug__:
        raise SystemExit("Run without -O to enable validation")
    totals = Counter()
    for m in range(3, 8):
        for c in combinations_with_replacement(range(1, 6), m):
            if sum(c) <= 12:
                for r in range(1, sum(c)):
                    # Even when labels coincide, changes in plans are exercised.
                    ranks = {k: range(-1, top(c, k) + 1) for k in range(2, m)}
                    examine(c[::-1], r, ranks, totals)
    print("grid", dict(totals), flush=True)
    totals.clear()
    for k in range(2, 5):
        e = (k + 1) // 2
        q = k - e
        c = (7,) * q + (6,) + (3,) * e + (2,) * q + (1,) * k
        slack = top(c, k) - (7 * k - 4 * e - 1)
        examine(c, 8, {k: (slack,)}, totals, (q + 1 + e, q + 1 + k))
    print("attainment", dict(totals), flush=True)
    totals.clear()
    for c, r, k, slack in (
        ((5, 4, 4, 3, 3, 2, 1, 1, 1), 4, 3, 0),
        ((8, 7, 6, 5, 4, 3, 2, 1, 1, 1), 3, 5, 1),
        ((10, 9, 8, 6, 5, 4, 3, 2, 1, 1, 1), 7, 3, 2),
    ):
        examine(c, r, {k: (slack,)}, totals)
    print("targeted", dict(totals), flush=True)


if __name__ == "__main__":
    main()
