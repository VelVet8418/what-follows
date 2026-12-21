"""Finite checks for the two-gate construction in TWO_GATES.md.

Python 3.10+, standard library. All ledgers are synthetic. Run with assertions.
The support generator in check_equal.py uses the disjoint-witness inequality.
Here every endpoint of a tested transfer is labelled by direct peak sums.
SPDX-License-Identifier: MIT
"""
from collections import Counter
from itertools import product
from math import comb, prod

from check_equal import positive_rows


def blocks(n, q, t):
    b = tuple(range(n - 1))
    a = tuple(range(n - 1, 2 * n - 1))
    g = (2 * n - 1, 2 * n)
    o = tuple(range(2 * n + 1, 2 * n + q + 1))
    l = tuple(range(2 * n + q + 1, 2 * n + q + t + 1))
    return b, a, g, o, l


def listed(c, groups):
    """Generate the five rows of the classification table."""
    b, a, g, o, l = groups

    def filled(s, deficit=None):
        return tuple((c[i] - int(i == deficit)) if i in s else 0
                     for i in range(len(c)))

    for j in o + l:
        yield "I", filled(a + (j,), j if j in o else None)
    for j in o:
        for i in a:
            yield "II", filled(a + (j,), i)
        for k in g:
            yield "III", filled(b + (k, j))
    for i in b + g:
        yield "IV", filled(b + g, i)
    for i in b:
        for j in a:
            yield "V", filled(tuple(k for k in b if k != i) + g + (j,))


def route(x, groups):
    """All queries before the terminal lookup, as a function of answers so far."""
    b, a, g, o, _ = groups
    n = len(a)
    s = n * (n + 3)
    if x[b[0]] == 0:
        first = (b[0],) + a
        total = sum(x[i] for i in a)
        if total == s - 1:
            return first + o
        if total in (s, n + 3):
            return first + b[1:] + g
        return first
    first = b + g
    missing = s + 1 - sum(x[i] for i in first)
    if missing == 2:
        return first + o
    if missing == n + 3:
        return first + a
    return first


def hard_reply(first, groups):
    """Pick the first transcript prescribed in the proof, before any follow-up."""
    b, a, g, o, l = groups
    n = len(a)
    values = [0] * sum(map(len, groups))
    unseen_o = set(o).difference(first)
    unseen_tail = set(o + l).difference(first)
    asked_g = set(g).intersection(first)
    if set(a).issubset(first) or not unseen_tail:
        case = "full"
        for i in b:
            values[i] = n + 4
        if not unseen_o:
            values[o[0]] = 2
        if len(asked_g) == 2 or (len(asked_g) == 1 and unseen_o):
            values[min(asked_g)] = 3
    elif not set(b + g).intersection(first):
        case = "zero"
    elif not set(a).intersection(first) and len(unseen_tail) == 1:
        case = "vary A"
        for i in b[1:]:
            values[i] = n + 4
        for i in g:
            values[i] = 3
    else:
        case = "fill A"
        for i in a:
            values[i] = n + 3
    return case, tuple(values[i] for i in first)


def verify(r, q, t):
    n = r - 1
    assert n >= 2 and q >= n and t >= 1
    groups = blocks(n, q, t)
    b, a, g, o, l = groups
    c = (n + 4,) * (n - 1) + (n + 3,) * n + (3, 3) + (2,) * q + (1,) * t
    m = len(c)
    columns = range(m)
    s = n * (n + 3)
    u, v = s + 1, s + 2
    depth, fixed = q + n + 1, q + 2 * n + 1
    batch = depth + min(n, t)
    assert sum(c[:2 * r - 1]) + 1 == u + v

    def passes(x):
        y = tuple(cap - val for cap, val in zip(c, x))
        return sum(sorted(x)[-r:]) >= u and sum(sorted(y)[-r:]) >= v

    passing = set(positive_rows(c, r, u, v))
    generated = list(listed(c, groups))
    assert len(generated) == len(passing) == (n + 3) * q + t + n * n + 1
    assert {x for _, x in generated} == passing
    assert Counter(k for k, _ in generated) == {
        "I": q + t, "II": n * q, "III": 2 * q, "IV": n + 1, "V": n * (n - 1)}
    edges = {}
    neighbors = [0] * m
    for x in passing:
        assert sum(x) == u and all(0 <= z <= w for z, w in zip(x, c)) and passes(x)
        path = route(x, groups)
        assert len(set(path)) == len(path) <= depth
        assert set(path).issubset(range(fixed))
        pair = tuple(x[i] for i in g)
        if pair == (0, 0):
            letters = g + b + o + l
        elif 0 in pair:
            letters = g + b + o
        else:
            letters = g + b + a
        if t >= n:
            letters = b + a + g + o
        assert len(letters) <= batch
        graph = [0] * m
        for i, value in enumerate(x):
            if not value:
                continue
            for j, cap in enumerate(c):
                if i == j or x[j] == cap:
                    continue
                y = list(x)
                y[i] -= 1
                y[j] += 1
                verdict = passes(y)
                assert verdict == (tuple(y) in passing)
                if not verdict:
                    graph[i] |= 1 << j
                    graph[j] |= 1 << i
                    assert i in path or j in path, (x, i, j, path)
                    assert i in letters or j in letters, (x, i, j, letters)
                if value >= 2 and not x[j]:
                    assert not verdict
        edges[x] = graph
        for i in columns:
            neighbors[i] |= graph[i]

    # The only pairs with no changing transfer consist of two unit columns.
    for i in columns:
        for j in range(i):
            assert bool(neighbors[i] & (1 << j)) == (j < fixed)

    # The depth adversary can reserve the two nonconstant positions independently.
    critical = {(next(i for i in g if x[i]), next(i for i in o if x[i]))
                for kind, x in generated if kind == "III"}
    assert critical == set(product(g, o))
    assert len(b + g + o) == depth and m - (depth - 1) > r

    # For each first-list type verify the prescribed reply. For every hidden
    # vertex i, at most m-batch hidden vertices including i avoid a
    # changing edge to i. Any larger set contains a changing edge.
    counts = Counter()
    weighted = 0
    for sizes in product(*(range(len(group) + 1) for group in groups)):
        if sum(sizes) >= batch:
            continue
        first = tuple(i for group, size in zip(groups, sizes) for i in group[:size])
        hidden = tuple(i for i in columns if i not in first)
        mask = sum(1 << i for i in hidden)
        case, reply = hard_reply(first, groups)
        matches = [graph for x, graph in edges.items()
                   if tuple(x[i] for i in first) == reply]
        assert matches, (r, q, t, sizes, case, reply)
        for i in hidden:
            incident = 0
            for graph in matches:
                incident |= graph[i]
            assert (mask & ~incident).bit_count() <= m - batch, (r, q, t, sizes, case, i)
        counts[case] += 1
        weighted += prod(comb(len(group), size) for group, size in zip(groups, sizes))
    assert weighted == sum(comb(m, k) for k in range(batch))
    branches = {"full", "zero", "fill A"}
    if t <= 2 * n:
        branches.add("vary A")
    assert set(counts) == branches
    print(r, q, t, m, len(passing), sum(counts.values()), weighted, depth, batch, fixed, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Checks require assertions")
    print("r q t m passing first_types first_sets D B2 F")
    for params in ((3, 2, 1), (3, 2, 2), (3, 4, 2), (3, 2, 5),
                   (4, 3, 1), (4, 3, 2), (4, 3, 3), (4, 4, 5),
                   (4, 4, 2), (4, 5, 1),
                   (5, 4, 1), (5, 4, 2), (5, 4, 3), (5, 4, 4), (5, 6, 4),
                   (6, 5, 5), (7, 6, 6)):
        verify(*params)
