"""Finite checks for UNEQUAL_RANKS.md. Python 3.10+, no packages.

The tree is constructed recursively. Candidate supports are enumerated by
capacity independently of the proposed path classification. Upper bounds
are tested on changing transfers. All two-batch first lists are checked
up to permutations of equal-capacity columns. Two small numerical examples
also receive a separate minimax check of sequential depth.
"""

from functools import lru_cache
from itertools import combinations, product
from math import comb


def maximum(s, e):
    return comb(s + e + 1, s) - 1


def tree(s, e, n, start=0):
    assert s <= n <= maximum(s, e)
    if s == 1:
        return [(i,) for i in range(start, start + n)]
    if e == 0:
        return [tuple(range(start, start + s))]
    cap = maximum(s - 1, e)
    first = n - 1 if n - 1 <= cap else min(cap, n - 1 - s)
    paths = [(start,) + subpath for subpath in tree(s - 1, e, first, start + 1)]
    left = n - 1 - first
    if left:
        paths += tree(s, e - 1, left, start + 1 + first)
    return paths


def children(paths):
    out = {}
    for path in paths:
        for j, vertex in enumerate(path):
            options = out.setdefault(path[:j], [])
            if vertex not in options:
                options.append(vertex)
    return out


def verify_tree(paths, s, e, n):
    assert len(paths) == len(set(paths))
    options = children(paths)
    vertices = [v for group in options.values() for v in group]
    assert sorted(vertices) == list(range(n))
    for path in paths:
        assert len(path) == s
        cost = sum(1 + options[path[:i]].index(v) for i, v in enumerate(path))
        assert cost <= s + e
        if path == paths[0]:
            assert cost == s


def high_capacities(paths, s, n, small):
    if small and s == 1:
        return (6,) + (7,) * (n - 1), 7
    if small:
        assert paths == [(0, 1), (0, 2), (3, 4)]
        return (9, 13, 14, 17, 6), 23
    parent = {}
    for path in paths:
        for j, v in enumerate(path):
            parent[v] = path[j - 1] if j else -1
    leaves = {p[-1] for p in paths}
    internal = sorted(set(range(n)) - leaves)
    potential = {v: (s + 3) ** (i + 1) for i, v in enumerate(internal)}
    base = (s + 2) * ((s + 3) ** len(internal) + 3)
    capacities = tuple(
        base + potential.get(v, 0) - potential.get(parent[v], 0)
        + int(v in leaves and v != paths[0][-1])
        for v in range(n)
    )
    return capacities, s * base + 1


def actual_rows(c, h, k, u, v):
    assert min(c) > 0 and u + v > sum(sorted(c, reverse=True)[:h + k - 1])
    for support in combinations(range(len(c)), h):
        excess = sum(c[i] for i in support) - u
        if excess < 0:
            continue
        available = sorted((c[i] for i in range(len(c)) if i not in support), reverse=True)
        if sum(available[:k]) < v:
            continue
        assert excess <= 1
        for deficit in (support if excess else (None,)):
            x = [0] * len(c)
            for i in support:
                x[i] = c[i] - int(i == deficit)
                assert x[i] > 0
            yield tuple(x)


def predicted_rows(c, paths, z, ordinary, units):
    for path in paths:
        primary = path == paths[0]
        for j in ordinary + (z if primary else units):
            x = [0] * len(c)
            for i in path:
                x[i] = c[i]
            x[j] = 2 if primary else 1
            yield tuple(x)
        for j in (z if primary else ordinary):
            for deficit in path:
                x = [0] * len(c)
                for i in path:
                    x[i] = c[i] - int(i == deficit)
                x[j] = c[j]
                yield tuple(x)


def changing_graph(c, x, passing):
    graph = [0] * len(c)
    for i, val in enumerate(x):
        if val == 0:
            continue
        for j, other in enumerate(x):
            if i == j or other == c[j]:
                continue
            y = list(x)
            y[i] -= 1
            y[j] += 1
            change = tuple(y) not in passing
            if val >= 2 and other == 0:
                assert change
            if change:
                graph[i] |= 1 << j
                graph[j] |= 1 << i
    return tuple(graph)


def separates(graph, hidden):
    return all(not (hidden >> i) & 1 or not (neighbors & hidden)
               for i, neighbors in enumerate(graph))


def minimax(c, graphs):
    rows = tuple(graphs)
    pairs = tuple(graphs.values())

    @lru_cache(maxsize=80_000)
    def depth(hidden, active):
        left = tuple(i for i in active if not separates(pairs[i], hidden))
        if not left:
            return 0
        best = hidden.bit_count() - 1
        for j in range(len(c)):
            if not (hidden >> j) & 1:
                continue
            groups = {}
            for i in left:
                groups.setdefault(rows[i][j], []).append(i)
            worst = 0
            for group in groups.values():
                worst = max(worst, 1 + depth(hidden ^ (1 << j), tuple(group)))
                if worst >= best:
                    break
            best = min(best, worst)
        return best

    result = depth((1 << len(c)) - 1, tuple(range(len(rows))))
    depth.cache_clear()
    return result


def check_lists(c, graphs, t):
    classes = {}
    for i, capacity in enumerate(c):
        classes.setdefault(capacity, []).append(i)
    groups = tuple(classes.values())
    count = 0
    for sizes in product(*(range(len(group) + 1) for group in groups)):
        if sum(sizes) > len(c) - t - 1:
            continue
        count += 1
        first = tuple(i for group, size in zip(groups, sizes) for i in group[:size])
        hidden = tuple(i for i in range(len(c)) if i not in first)
        hidden_mask = sum(1 << i for i in hidden)
        replies = {}
        for x, graph in graphs.items():
            replies.setdefault(tuple(x[i] for i in first), []).append(graph)

        def defeats(incident):
            for i in hidden:
                neighbors = 0
                for graph in incident:
                    neighbors |= graph[i]
                if (hidden_mask & ~neighbors).bit_count() > t:
                    return False
            return True

        assert any(defeats(incident) for incident in replies.values()), sizes
    return count


def check(h, k, small=False, extra=0):
    s = h - 1
    e = next(x for x in range(1, k) if s + k - x <= maximum(s, x))
    q, t = k - e + extra, k
    n = s + k - e
    paths = tree(s, e, n)
    verify_tree(paths, s, e, n)
    high, target = high_capacities(paths, s, n, small)
    assert min(high) > 3
    low, mid = target - 2, target
    subsets = {a for a in combinations(range(n), s)
               if low <= sum(high[i] for i in a) <= mid}
    assert subsets == set(paths)
    c = high + (3,) * e + (2,) * q + (1,) * t
    u, v = target + 1, sum(c[:n + e]) - target
    z = tuple(range(n, n + e))
    ordinary = tuple(range(n + e, n + e + q))
    units = tuple(range(n + e + q, len(c)))
    passing = set(actual_rows(c, h, k, u, v))
    assert passing == set(predicted_rows(c, paths, z, ordinary, units))
    graphs = {x: changing_graph(c, x, passing) for x in passing}
    options = children(paths)
    depth = q + s + e
    for x, graph in graphs.items():
        asked = set()
        path = ()
        while len(path) < s:
            for i in options[path]:
                asked.add(i)
                if x[i]:
                    path = path + (i,)
                    break
            else:
                raise AssertionError(x)
        if path == paths[0]:
            asked.update(z + ordinary)
        elif sum(x[i] for i in path) == target - 1:
            asked.update(ordinary)
        else:
            asked.update(range(n + e))
        assert len(asked) <= depth
        assert separates(graph, sum(1 << i for i in range(len(c)) if i not in asked))
        assert separates(graph, sum(1 << i for i in units))
    assert sum(all(x[i] == c[i] for i in paths[0]) for x in passing) == q + e
    first_lists = check_lists(c, graphs, t)
    independent = minimax(c, graphs) if small and k == 4 else None
    assert independent is None or independent == depth
    print(h, k, e, q, t, len(c), len(paths), len(passing), first_lists,
          depth, q + s + k, independent if independent is not None else "-")


if __name__ == "__main__":
    count = 0
    for height in range(1, 5):
        for slack in range(4):
            for size in range(height, maximum(height, slack) + 1):
                verify_tree(tree(height, slack, size), height, slack, size)
                count += 1
    print("Ordered tree sizes verified", count)
    print("h k e q t m paths passing first_list_types D B2 minimax")
    check(2, 4, small=True)
    check(3, 4, small=True)
    check(2, 7, small=True)
    check(3, 4, extra=1)
    check(3, 6)
    check(4, 5)
    check(4, 7)
