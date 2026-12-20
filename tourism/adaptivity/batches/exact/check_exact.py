"""Exercise the proof lists in EXACT_TOTAL.md on finite instances.

Run with Python 3.10+ and assertions enabled. No third-party packages.
Use decision-changing transfers to compute sequential depth and verify
the stated plans. The last reported cost is the cost of the constructed
plan. This script does not optimize over two-batch strategies.
"""

from collections import Counter
from functools import lru_cache


CASES = (
    ((4, 4, 3, 2, 2, 1), (2,), (4,), (2,)),
    ((5, 4, 4, 3, 3, 2, 1, 1, 1), (2, 3, 4), (1, 2, 3, 4, 6, 8), (0, 1, 2, 4)),
    ((8, 7, 6, 5, 4, 3, 2, 1, 1, 1), (3, 5), (3, 4, 6, 9), (0, 1, 2, 3)),
    ((10, 9, 8, 6, 5, 4, 3, 2, 1, 1, 1), (3,), (7,), (1, 2)),
    ((9, 8, 7, 6, 2, 2, 2, 2, 1, 1, 1), (4,), (3, 4), (0, 1)),
    ((7, 7, 6, 3, 3, 2, 2, 1, 1, 1, 1), (4,), (8,), (4,)),
)


def bitmask(indices):
    return sum(1 << i for i in indices)


def rows(c, r):
    """All feasible rows supported on at most two positions."""
    for i, capacity in enumerate(c):
        if capacity >= r:
            x = [0] * len(c)
            x[i] = r
            yield tuple(x)
        for j in range(i):
            for val in range(max(1, r - c[j]), min(capacity, r - 1) + 1):
                x = [0] * len(c)
                x[i], x[j] = val, r - val
                yield tuple(x)


def boundary(c, passing):
    """Pairs of positions on which a single transfer flips a passing row."""
    result = {}
    for x in passing:
        edges = set()
        for i, v in enumerate(x):
            if v == 0:
                continue
            for j, w in enumerate(x):
                if i == j or w == c[j]:
                    continue
                z = list(x)
                z[i] -= 1
                z[j] += 1
                if tuple(z) not in passing:
                    edges.add((1 << i) | (1 << j))
        if edges:
            result[x] = tuple(edges)
    return result


def tree(c, edges):
    """Minimax over unresolved transfers. Return D and a first list for small D.

    A fixed-answer fiber is connected by unit transfers. It has both labels
    exactly when a passing endpoint has a changing pair still hidden.
    Every query outside a pair keeps its two endpoints together. Querying
    a member of the pair separates them for good. A discarded passing row
    thus never needs to be reintroduced in a descendant.
    """
    rows = tuple(edges)
    incidence = tuple(edges.values())

    @lru_cache(maxsize=50_000)
    def solve(hidden, active):
        active = tuple(i for i in active if any(
            p & hidden == p for p in incidence[i]))
        if not active:
            return 0, -1
        best = hidden.bit_count()
        position = -1
        for j in range(len(c)):
            if not (hidden >> j) & 1:
                continue
            # Two still hidden positions of equal capacity are interchangeable.
            if j and c[j] == c[j - 1] and (hidden >> (j - 1)) & 1:
                continue
            groups = {}
            for i in active:
                groups.setdefault(rows[i][j], []).append(i)
            worst = 0
            for group in sorted(groups.values(), key=len, reverse=True):
                cost, _ = solve(hidden ^ (1 << j), tuple(group))
                worst = max(worst, 1 + cost)
                if worst >= best:
                    break
            if worst < best:
                best, position = worst, j
        assert position >= 0  # asking all but one position always suffices
        return best, position

    hidden = (1 << len(c)) - 1
    active = tuple(range(len(rows)))
    optimum, _ = solve(hidden, active)
    zero_path = []
    while True:
        cost, j = solve(hidden, active)
        if cost == 0:
            break
        zero_path.append(j)
        hidden ^= 1 << j
        active = tuple(i for i in active if rows[i][j] == 0)
    solve.cache_clear()
    return optimum, frozenset(zero_path)


def verify(c, k, r, slack, trace, plans=None):
    """Optionally record second lists at plans[first list][first reply].

    The absence of a reply means no passing completion. Reject it immediately.
    """
    m = len(c)
    assert 2 <= k < m and 0 < r < sum(c)
    assert tuple(sorted(c, reverse=True)) == c and c[-1] > 0
    assert isinstance(slack, int)
    universe = frozenset(range(m))
    v = sum(c[:k]) - slack
    passing = {x for x in rows(c, r)
               if sum(sorted((cap - val for cap, val in zip(c, x)),
                             reverse=True)[:k]) >= v}
    edges = boundary(c, passing)
    depth, zero_path = tree(c, edges)
    d = k // 2
    a = d + 1
    core = frozenset(range(k + 1))
    outside = universe - core
    b = c[k]
    high = frozenset(i for i in core if c[i] > b + slack)
    low = core - high
    u = {i: slack if i in high else c[i] for i in core}
    ordinary = frozenset(i for i in outside if c[i] >= 2)
    strong = frozenset(i for i in outside if c[i] >= r - 1)
    fixed = False
    if depth <= a:
        label, first = "zero_path", zero_path
    elif depth >= m - 2:
        label, first, fixed = "deep", universe - {m - 1}, True
    elif r <= 2 or not ordinary:
        label, first, fixed = "core", core, True
    elif slack == 0 and strong:
        label, first = "tight", low | strong
    elif r == 3:
        if slack >= 2 or len(low) > a:
            label, first, fixed = "three_fixed", core | ordinary, True
            if len(first) == m:
                first = universe - {m - 1}
        else:
            label, first = "three_small", low
    else:
        label = "general"
        first = frozenset(sorted(core, key=lambda i: (-u[i], i))[:a])
    trace["instance", label] += 1
    if plans is not None:
        plans[first] = {}
    replies = {}
    for x in passing:
        reply = tuple(x[i] for i in sorted(first))
        replies.setdefault(reply, []).append(x)
    worst = len(first)
    for reply, group in replies.items():
        positives = sum(val > 0 for val in reply)
        residual = r - sum(reply)
        second = frozenset()
        hidden = universe - first
        if fixed or positives >= 2 or residual == 0:
            pass
        elif label == "tight":
            if positives == 1 and residual == 1:
                second = min((high, hidden - high), key=len)
            else:
                second = ordinary - strong
        elif label == "three_small" and max(reply, default=0) < 2:
            second = ordinary
        elif positives == 1:
            candidates = frozenset(i for x in group for i in hidden if x[i])
            if residual == 1:
                second = min((candidates, hidden - candidates), key=len)
                trace["reply", "unit"] += 1
            elif label == "zero_path" and candidates == hidden:
                second = hidden - {min(hidden)}
            else:
                second = candidates
                reason = "single_at_first" if residual == r - 1 else "large_at_first"
                trace["reply", reason] += 1
        elif label == "general":
            possible = {i for x in group for i in outside if x[i] >= 2}
            if not possible:
                second = core - first
                trace["reply", "no_ordinary"] += 1
            else:
                p = max(possible)
                prefix = frozenset(i for i in outside if i <= p)
                threshold = max(2, r - c[p])
                eligible = frozenset(i for i in core if u[i] >= threshold)
                second = prefix
                if len(eligible) >= a + 1:
                    second |= core - first
                    trace["reply", "many_partners"] += 1
                elif any(x[i] >= 2 for x in group for i in high):
                    second |= core - first
                    trace["reply", "high_positive"] += 1
                else:
                    trace["reply", "ordinary_only"] += 1
        assert first.isdisjoint(second) and second <= universe
        if plans is not None:
            plans[first][reply] = second
        total = first | second
        worst = max(worst, len(total))
        assert len(total) <= depth + d, (c, k, r, slack, label, reply, depth, total)
        asked = bitmask(total)
        for x in group:
            assert all(pair & asked for pair in edges.get(x, ())), (
                c, k, r, slack, label, reply, depth, total, x)
    assert worst <= depth + d
    return depth, worst


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable validation")
    trace = Counter()
    settings = 0
    for capacities, ks, totals, slacks in CASES:
        for rank in ks:
            for total in totals:
                for sigma in slacks:
                    result = verify(capacities, rank, total, sigma, trace)
                    settings += 1
    assert settings == 112 and result == (5, 7)
    print("Instances", settings)
    for key, count in sorted(trace.items()):
        print(*key, count)
    print("Last example sequential depth and plan cost", *result)
