"""Exact finite checks for When two batches cost two extra queries.

Python 3.10+, standard library. All inputs are synthetic. No project imports.
SPDX-License-Identifier: MIT
"""

from collections import Counter
from functools import cache
from itertools import combinations


def check(ok, message):
    if not ok:
        raise AssertionError(message)


def rows(c, total):
    """List the whole fixed-sum box, pruning only infeasible partial sums."""
    if not c:
        if total == 0:
            yield ()
        return
    for first in range(max(0, total - sum(c[1:])), min(c[0], total) + 1):
        for rest in rows(c[1:], total - first):
            yield (first,) + rest


def vote(c, x, h, k, u, v):
    """Both thresholds here are inclusive."""
    y = tuple(b - z for b, z in zip(c, x))
    return sum(sorted(x, reverse=True)[:h]) >= u and sum(sorted(y, reverse=True)[:k]) >= v


def split(c, total, h, k, u, v):
    passed, failed = [], []
    for x in rows(c, total):
        (passed if vote(c, x, h, k, u, v) else failed).append(x)
    return passed, failed


def projection(x, subset):
    return tuple(x[i] for i in subset)


def bits(subset):
    return sum(1 << i for i in subset)


def measure(c, passed, failed):
    """Use only equality of replies. Do not use the unit-transfer lemma."""
    m = len(c)
    sets = [s for n in range(m + 1) for s in combinations(range(m), n)]
    masks = [bits(s) for s in sets]

    # A bit in a failed row mask identifies one feasible failing row.
    # one[i][z] collects the failing rows answering z at column i.
    one = [[0] * (b + 1) for b in c]
    for j, x in enumerate(failed):
        flag = 1 << j
        for i, value in enumerate(x):
            one[i][value] |= flag

    # A bit in conflict[S] identifies a passing row with a failing
    # counterpart on S. The answer groups index passing rows as well.
    conflict = {}
    groups = {}
    for s, mask in zip(sets, masks):
        by_reply = {}
        ambiguous = 0
        for j, x in enumerate(passed):
            reply = projection(x, s)
            by_reply[reply] = by_reply.get(reply, 0) | (1 << j)
            compatible = (1 << len(failed)) - 1
            for i in s:
                compatible &= one[i][x[i]]
            if compatible:
                ambiguous |= 1 << j
        groups[mask] = by_reply
        conflict[mask] = ambiguous

    fixed = min(s.bit_count() for s in masks if not conflict[s])
    prefix = min(n for n in range(m + 1) if not conflict[(1 << n) - 1])

    @cache
    def tree(s, group):
        if not (conflict[s] & group):
            return 0
        return 1 + min(
            max(tree(s | bit, group & child) for child in groups[bit].values()
                if group & child)
            for bit in (1 << i for i in range(m)) if not s & bit
        )

    depth = tree(0, (1 << len(passed)) - 1)
    tree.cache_clear()
    # Each union Q of both lists must separate every passing row
    # in its first-reply group from all failing rows on Q.
    totals = {}
    for first in masks:
        supersets = [q for q in masks if q & first == first]
        totals[first] = max(
            next(q.bit_count() for q in supersets if not (conflict[q] & group))
            for group in groups[first].values()
        )
    batch = min(totals.values())

    # For certificates, the projection may depend on the entire input.
    yes_cert = max(next(s.bit_count() for s in masks if not conflict[s] & (1 << j))
                   for j in range(len(passed)))
    no_cert = max(next(len(s) for s, mask in zip(sets, masks)
                       if projection(x, s) not in groups[mask]) for x in failed)
    return (max(yes_cert, no_cert), depth, batch, fixed, prefix), totals, groups, conflict


def ten_tree(x):
    """The printed strategy, stopping on an impossible sum on A."""
    b1, b2, a1, a2, g, o1, o2 = x[:7]
    if g > 0:
        return g == 3 and sorted((b1, b2)) == [0, 6] and 2 in (o1, o2), 5
    if a1 + a2 == 10:
        return b1 == b2 == 0, 5
    if a1 + a2 == 9:
        return 2 in (o1, o2), 5
    return False, 3


def ten_patterns():
    out = set()
    for j in range(5, 10):
        x = [0, 0, 5, 5, 0, 0, 0, 0, 0, 0]
        x[j] = 1
        out.add(tuple(x))
    for j in (5, 6):
        for i in (0, 1):
            x = [0, 0, 5, 5, 0, 0, 0, 0, 0, 0]
            x[2 + i], x[j] = 4, 2
            out.add(tuple(x))
            x = [0] * 10
            x[i], x[4], x[j] = 6, 3, 2
            out.add(tuple(x))
    return out


def report(name, result, expected):
    print(name, result)
    check(result == expected, f"{name} expected {expected}")


def ten():
    c = (6, 6, 5, 5, 3, 2, 2, 1, 1, 1)
    passed, failed = split(c, 11, 3, 3, 11, 15)
    check(set(passed) == ten_patterns(), "ten-column classification")
    check(all(ten_tree(x)[0] for x in passed), "rejected a passing row")
    check(not any(ten_tree(x)[0] for x in failed), "accepted a failing row")
    witness = (0, 0, 5, 5, 0, 0, 0, 1, 0, 0)
    moved = (0, 1, 5, 5, 0, 0, 0, 0, 0, 0)
    check(witness in passed and moved in failed, "unit move from column 8 to column 2")
    costs, totals, groups, conflict = measure(c, passed, failed)
    report("Ten columns", (len(passed + failed), len(passed), costs),
           (24452, 13, (3, 5, 7, 7, 7)))
    lengths = Counter(ten_tree(x)[1] for x in passed + failed)
    report("Depth and number of rows", sorted(lengths.items()), [(3, 8670), (5, 15782)])
    report("Total cost and number of first lists", sorted(Counter(totals.values()).items()),
           [(7, 167), (8, 671), (9, 185), (10, 1)])
    report("First lists of length at most six",
           sum(s.bit_count() <= 6 for s in totals), 848)
    first = 1 << 4
    gate_cost = {}
    for (value,), group in groups[first].items():
        gate_cost[value] = min(q.bit_count() for q in totals
                               if q & first and not group & conflict[q])
    report("Gate reply and total cost on branches admitting success", gate_cost, {0: 7, 3: 5})


def drop_one():
    """Post-draft finite check. Retain the first total and both thresholds."""
    base = (6, 6, 5, 5, 3, 2, 2, 1, 1, 1)
    for value in sorted(set(base)):
        i = base.index(value)
        c = base[:i] + base[i+1:]
        passed, failed = split(c, 11, 3, 3, 11, 15)
        if value >= 3:
            check(not passed and failed, f"Decision must be constant after dropping {value}")
            continue
        costs, totals, groups, conflict = measure(c, passed, failed)
        expected = ((13906, 12, (3, 5, 6, 7, 7)) if value == 1
                    else (10430, 8, (3, 5, 6, 6, 6)))
        report(f"Delete one capacity {value}", (len(passed) + len(failed), len(passed), costs), expected)
        if value == 1:
            first = bits((2,))
            check(totals[first] == 6, "First ask C")
            second = {(0,): (0, 1, 4, 5, 6), (4,): (3, 5, 6), (5,): (3, 5, 6, 7, 8)}
            check(groups[first].keys() == second.keys(), "Unexpected C value on a passing row")
            for reply, extra in second.items():
                queries = first | bits(extra)
                check(queries.bit_count() <= 6 and not (groups[first][reply] & conflict[queries]),
                      f"Bad follow-up after C={reply[0]}")


def check_boundary(totals, groups, conflict):
    # One-based column 3 is held back. Columns 1, 2, 4, 5 are read first.
    first = bits((0, 1, 3, 4))
    choices = {}
    for answer, group in groups[first].items():
        choices[answer] = [i + 1 for i in (2, 5) if not group & conflict[first | (1 << i)]]
    check(all(choices.values()), "no available follow-up")
    report("Unique follow-ups", (choices[(6, 11, 0, 0)], choices[(10, 11, 0, 0)]),
           ([3], [6]))
    report("Total costs for omissions 1 to 5",
           [totals[bits(range(5)) ^ (1 << i)] for i in range(5)], [6, 6, 5, 5, 5])


def compact(a, p, extra, expected_size):
    high = p + 3
    big = 2 * high - 1
    c = (big,) * (a - 1) + tuple(range(high, 3, -1)) + (2,) + (1,) * extra
    total, target = (a - 1) * big + 1, sum(range(4, high + 1)) - 1
    passed, failed = split(c, total, a, p, total, target)
    costs, totals, groups, conflict = measure(c, passed, failed)
    expected = expected_size, a * (p + 1) + extra, (a, a, a, a + p, a + p)
    report(f"Compact ({a},{p}) with {extra} unit columns",
           (len(passed + failed), len(passed), costs), expected)

    def follows(x):
        residual = total - sum(x[:a - 1])
        if residual == 1:
            return True
        if residual == 2:
            return x[a - 1 + p] == 2
        if 4 <= residual <= high and big + 1 - residual in x[:a - 1]:
            return x[a - 1 + high - residual] == residual
        return False

    check(all(map(follows, passed)) and not any(map(follows, failed)), "compact plan")
    if a == p == 3 and extra == 1:
        check_boundary(totals, groups, conflict)
    if a < p:
        rev, rest = split(c, sum(c) - total, p, a, target, total)
        report("Swapped rows", (len(rev + rest), len(rev), measure(c, rev, rest)[0]), expected)


def prefix():
    c = (5, 5, 5, 2, 2, 1)
    passed, failed = split(c, 5, 3, 3, 5, 14)
    check(all(x[3:5] == (2, 2) for x in passed), "prefix positives")
    check(all(x[3:5] != (2, 2) for x in failed), "prefix negatives")
    report("Prefix", (len(passed + failed), len(passed), measure(c, passed, failed)[0]),
           (156, 4, (2, 2, 2, 2, 5)))


def larger_rank(r, expected):
    """Count all rows, then inspect only those meeting the first threshold."""
    n = r - 1
    c = (r + 3,) * n + (r + 2,) * n + (3,) + (2,) * n + (1,) * r
    total, target = n * (r + 2) + 1, n * (r + 3) + 3
    count = [1] + [0] * total
    for b in c:
        count = [sum(count[max(0, j - b):j + 1]) for j in range(total + 1)]

    # The first threshold is the total, equivalent to support size <= r.
    candidates = 0
    passed = set()
    for size in range(1, r + 1):
        for support in combinations(range(len(c)), size):
            caps = tuple(c[i] - 1 for i in support)
            for values in rows(caps, total - size):
                candidates += 1
                x = [0] * len(c)
                for i, value in zip(support, values):
                    x[i] = value + 1
                if vote(c, x, r, r, total, target):
                    passed.add(tuple(x))
    report(f"Rank {r} at m = {len(c)}", (count[total], candidates, len(passed)), expected)

    patterns = set()
    base = [0] * n + [r + 2] * n + [0] * (1 + n + r)
    for j in range(2 * n + 1, len(c)):
        x = base.copy()
        x[j] = 1
        patterns.add(tuple(x))
        if c[j] == 2:
            for i in range(n):
                x = base.copy()
                x[i + n] -= 1
                x[j] = 2
                patterns.add(tuple(x))
                x = [r + 3] * n + [0] * (n + 1 + n + r)
                x[i], x[2 * n], x[j] = 0, 3, 2
                patterns.add(tuple(x))
    check(passed == patterns, "equal-rank classification")


if __name__ == "__main__":
    print("Full checks give feasible and passing counts, then (Cmax, D, B2, F, P)")
    ten()
    drop_one()
    prefix()
    compact(2, 2, 1, 174)
    compact(2, 3, 1, 1084)
    compact(3, 3, 1, 10640)
    compact(3, 3, 2, 21982)
    print("Classification checks give feasible, first threshold and passing counts")
    larger_rank(3, (24452, 244, 13))
    larger_rank(4, (10222809, 3349, 25))
    larger_rank(5, (7256505126, 50706, 41))
    print("All finite checks passed.")
