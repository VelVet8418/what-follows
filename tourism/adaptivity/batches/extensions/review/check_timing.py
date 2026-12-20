"""Finite stress tests of the rank-three reply rules in the adjacent snapshot.

Use python -B check_timing.py without optimization. Each leaf constructs its
own completions. A separate bottom-up check detects dependence on future
queries, even if both completions at every single leaf are locally correct.
Indices in this file are zero based. No imports from the research project.
"""

from itertools import product
from math import perm


def peak(x):
    return sum(sorted(x)[-3:])


def change(x, source, target):
    y = x.copy()
    y[source] -= 1
    y[target] += 1
    return y


def check(c, R, U, V, depth, leaf):
    """leaf(query prefix, prefix extended to all columns) returns pass, fail."""
    universe = tuple(range(len(c)))
    assert list(c) == sorted(c, reverse=True)

    def descend(q):
        remaining = tuple(i for i in universe if i not in q)
        if len(q) == depth:
            yes, no = leaf(q, q + remaining)
            for x, result in ((yes, True), (no, False)):
                assert len(x) == len(c) and sum(x) == R, (q, x, R)
                assert all(0 <= v <= u for u, v in zip(c, x)), (q, x)
                y = [u - v for u, v in zip(c, x)]
                assert (peak(x) >= U and peak(y) >= V) == result, (q, x, U, V)
            assert all(yes[i] == no[i] for i in q), (q, yes, no)
            return tuple(yes[i] for i in q)
        agreed = None
        for i in remaining:
            old = descend(q + (i,))[:-1]
            assert agreed is None or agreed == old, ("late revision", q, agreed, old)
            agreed = old
        return agreed

    descend(())
    return perm(len(c), depth)


def write(x, indices, values):
    for i, v in zip(indices, values, strict=True):
        x[i] = v


def select(order, positions):
    return [i for i in order if i in positions]


def list_pair(x, order, M, j, movable, ordinary):
    """Specialize to t=2, d=1. The ordinary list ends in a positive if any."""
    asked = select(order, set(M) | {j})[:len(M) - 1]
    free = select(order, M)
    if j in asked:
        write(x, free[:-2], movable + ordinary[:-1])
        x[j] = int(ordinary[-1] > 0)
        donor, up = free[-1], free[-2]
        x[donor] = max(ordinary[-1], 1)
    else:
        write(x, free[:-1], movable + ordinary)
        donor, up = j, free[-1]
        x[donor] = 1
    x[up] = 2
    return change(x, donor, up), x


def joint(k):
    c = [8, 8, 5, 4, 4, 4, 3]
    A = [5, 3 if k == 1 else 4]
    large = {2, 3} if k == 2 else {2}
    M = set(range(2, 7)) - large

    def leaf(q, order):
        no = [0, 0, *A, 2, 1, 2]
        places = select(order, M)
        write(no, places[:-2], A[k:] + [2])
        up, donor = sorted(places[-2:], key=c.__getitem__)
        no[up], no[donor] = 2, 1
        yes = change(no, donor, up)
        if len(M.intersection(q)) >= len(M) - 1:
            no = change(yes, min(large.difference(q)), min({0, 1}.difference(q)))
        return yes, no

    return check(c, sum(A) + 5, sum(A) + 3, 20, 3, leaf)


def split(g, k, r0, pos):
    A = [[2, 3], [5, 2], [5, 4]][k]
    c = [8, 8, 8, 5, 5] + [3] * (g + 1) + [1]
    M = set(range(3 + k, 6 + g))
    j = len(c) - 1
    a = max(0, r0 - 4)
    b = r0 - a - 2
    ordinary = [pos] * g

    def leaf(q, order):
        W = select(order, range(3))
        x = [0, 0, 0, *A] + [0] * (g + 2)
        write(x, W, [a, 2, b])
        if not g and k < 2:
            write(x, select(order, M), A[k:] + [2])
            x[j] = 1
            dw = len(select(q, W))
            if dw < 2:
                return change(x, W[2], W[1]), x
            return change(x, W[2] if dw == 2 else j, select(order, M)[-1]), x
        yes, no = list_pair(x, order, M, j, A[k:], ordinary)
        local = select(q, M | {j})
        if len(local) < len(M):
            return yes, no
        if len(select(q, W)) <= 1:
            return change(no, W[2], W[1]), no
        assert k == 2
        if q.index(local[len(M) - 1]) < q.index(W[1]):
            yes = change(no, W[2], W[1])
        return yes, change(yes, 3, W[2])

    U = sum(A) + 3
    return check(c, U + r0 + sum(ordinary), U, 24 - r0, g + 3, leaf)


def unique(g, k, pos):
    c = [8, 8, 6, 6] + [5] * (g + 1) + [3, 1]
    j = len(c) - 1
    large = list(range(5 + g - k, 5 + g))
    A = [[2, 3], [5, 2], [5, 4]][k]
    M = set(range(2, j)).difference(large)
    ordinary = [pos] * g
    r = int(not g or pos == 2)

    def leaf(q, order):
        x = [0] * len(c)
        B = select(order, {0, 1})
        x[B[0]] = r
        write(x, large, A[:k])
        h, h2 = select(order, {2, 3})
        if not g:
            other = select(order, M - {h})
            if len(select(q, B)) == 2 and j in q:
                other = [i for i in other if i != h2] + [h2]
            write(x, other, A[k:] + [3])
            if M.issubset(q):
                return x, change(x, min(set(large).difference(q)), B[1])
            target = B[1] if B[1] not in q else j if j not in q else h
            return x, change(x, other[-1], target)
        local = select(order, M | {j})
        if h in local[:len(M) - 1]:
            yes, no = list_pair(x, order, M - {h}, j, A[k:], ordinary)
        else:
            write(x, select(order, M - {h, h2}), A[k:] + ordinary)
            if pos:
                x[j] = 1
                x[local[len(M) - 2]] -= 1
            x[h2] = 3
            yes, no = x, change(x, h2, h)
        if len(select(q, M | {j})) >= len(M):
            no = change(yes, min(set(large).difference(q)), B[1])
        return yes, no

    U = sum(A) + 3
    return check(c, U + r + sum(ordinary), U, 22 - r, g + 3, leaf)


def delta(g, k, h):
    A = [[2, 3], [5, 3], [5, 4]][k]
    c = [8, 8, 8, 5, 5] + [3] * (g + 1) + [2, 1]
    large = set(range(3, 3 + k))
    M = set(range(3 + k, 6 + g))
    L = [len(c) - 2, len(c) - 1]
    ordinary = [2] * (g - 1) + [1] if g else []

    def leaf(q, order):
        W = select(order, range(3))
        x = [0, 0, 0, *A] + [0] * (g + 3)
        x[W[0]] = 2
        write(x, L, [h - 1, 1])
        first = select(order, L)[0]
        before = len(M.intersection(order[:order.index(first)]))
        pool = select(order, M)
        values = A[k:] + ordinary + [3]
        dm = len(M.intersection(q))
        if g and before >= len(M) - 1:
            values[-2:] = [3, 1]
            if before == len(M) - 1 and first in q:
                x[L[1]] -= 1
                values[-1] += 1
        write(x, pool, values)
        hidden = large.difference(q)
        if g and dm <= len(M) - 2:
            return x, change(x, pool[values.index(3, 2 - k)], pool[values.index(1, 2 - k)])
        if dm < len(M) and (not g or before < len(M) - 1):
            return x, change(x, pool[-1], W[2] if W[2] not in q else L[0])
        if hidden:
            return x, change(x, min(hidden), pool[-1] if dm < len(M) else W[2])
        return x, change(x, pool[-1] if first in q else L[1], W[2])

    U = sum(A) + 3
    return check(c, U + 2 + h + sum(ordinary), U, 22, g + 3, leaf)


def common(g, shared):
    c = [6] * 5 + [3] * (g + 1) + [1]
    first = {0, 1}
    second = {1, 2} if shared else {2, 3}
    M = set(range(5, 6 + g))
    j = len(c) - 1

    def leaf(q, order):
        x = [0] * len(c)
        a = first if select(order, first ^ second)[0] in second else second
        write(x, sorted(a, key=lambda i: i != 1), [4, 3])
        W = select(order, set(range(5)) - a)
        x[W[0]] = 2
        yes, no = list_pair(x, order, M, j, [], [0] * g)
        if len(select(q, M | {j})) >= len(M):
            no = change(yes, min(a.difference(q)), W[2])
        return yes, no

    return check(c, 12, 10, 16, g + 3, leaf)


def gap(k, r):
    A = [[2, 3], [5, 2], [5, 4]][k]
    c = [8, 8, 5, 5, 5, 5, 1]
    large = set(range(3, 3 + k))
    M = {2, 3, 4, 5} - large

    def leaf(q, order):
        x = [0, 0, 0, *A, 0, 0]
        h = select(order, {2, 5})[0]
        x[h] = r
        others = select(order, M - {h})
        write(x, others, A[k:] + [3])
        B = select(order, {0, 1})
        if M.issubset(q):
            return x, change(x, min(large.difference(q)), B[1])
        if B[1] not in q or 6 not in q:
            return x, change(x, others[-1], B[1] if B[1] not in q else 6)
        if r == 2:
            x = change(x, h, q[-1])
        return x, change(x, others[-1], h)

    U = sum(A) + 3
    return check(c, U + r, U, 21 - r, 3, leaf)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    tests = [
        (joint, [(1,), (2,)]),
        (split, [(g, k, r, i) for g, k, r in product(range(2), range(3), [3, 5, 6])
                 for i in ([0, 1] if g else [0])]),
        (unique, [(0, k, 0) for k in range(2)] + list(product([1], range(3), [0, 2]))),
        (delta, [(g, k, h) for g, k in product(range(3), range(3))
                 for h in ([1, 3] if g else [1, 2])]),
        (common, list(product(range(2), [False, True]))),
        (gap, list(product(range(3), [1, 2]))),
    ]
    total = 0
    for fn, args in tests:
        n = sum(fn(*a) for a in args)
        total += n
        print(f"{fn.__name__:8} {len(args):2d} cases  {n:7d} ordered leaves")
    print(f"total    {sum(len(a) for _, a in tests):2d} cases  {total:7d} ordered leaves")
