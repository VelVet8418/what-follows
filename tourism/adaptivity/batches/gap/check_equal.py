"""Finite checks for the equal-rank family in EQUAL_RANKS.md.

For each parameter triple, enumerate candidate supports, all passing rows
and every incident unit transfer. Check the sequential lists and the fixed
prefix on those transfers. Exclude every cheaper two-batch plan, reducing
first lists only by permutations within identical-capacity groups.

Run with Python 3.10 or later. No third-party packages are required.
"""

from itertools import combinations, product

CASES = (
    (3, 2, 3), (3, 5, 3), (3, 2, 6),
    (4, 3, 4), (4, 5, 6),
    (5, 4, 5), (5, 6, 5),
    (6, 5, 6), (7, 6, 7),
)


def mask(indices):
    return sum(1 << i for i in indices)


def positive_rows(c, rank, u, v):
    """Generate passing inputs independently of the three listed types.

    The inequality checked here forces exactly rank positive positions and
    a disjoint second witness. Enumerate each possible support. On a support
    with enough complementary capacity, generate all admissible assignments.
    """
    columns = tuple(range(len(c)))
    assert sum(c[:2 * rank - 1]) < u + v
    x = [0] * len(c)
    for support in combinations(columns, rank):
        if sum(c[i] for i in support) < u:
            continue
        available = [c[i] for i in columns if i not in support]
        if sum(available[:rank]) < v:
            continue

        def fill(pos, remaining):
            if pos == rank:
                if remaining == 0:
                    yield tuple(x)
                return
            i = support[pos]
            least = max(1, remaining - sum(c[j] for j in support[pos + 1:]))
            most = min(c[i], remaining - (rank - pos - 1))
            for val in range(least, most + 1):
                x[i] = val
                yield from fill(pos + 1, remaining - val)
            x[i] = 0

        yield from fill(0, u)


def predicted(c, a, b, g, ordinary, units):
    for j in ordinary + units:
        x = [0] * len(c)
        for i in a:
            x[i] = c[i]
        x[j] = 1
        yield tuple(x)
    for j in ordinary:
        for k in a:
            x = [0] * len(c)
            for i in a:
                x[i] = c[i] - int(i == k)
            x[j] = 2
            yield tuple(x)
        for omitted in b:
            x = [0] * len(c)
            for i in b:
                if i != omitted:
                    x[i] = c[i]
            x[g], x[j] = 3, 2
            yield tuple(x)


def changes(c, x, passing):
    graph = [0] * len(c)
    for i in range(len(c)):
        if not x[i]:
            continue
        for j in range(len(c)):
            if i == j or x[j] == c[j]:
                continue
            z = list(x)
            z[i] -= 1
            z[j] += 1
            if x[i] >= 2 and x[j] == 0:
                assert tuple(z) not in passing
            if tuple(z) not in passing:
                graph[i] |= 1 << j
                graph[j] |= 1 << i
    return tuple(graph)


def sufficient(graph, asked):
    return all((asked >> i) & 1 or not (edges & ~asked)
               for i, edges in enumerate(graph))


def check(r, q, t):
    assert r >= 3 and q >= r - 1 and t >= r
    c = (r + 3,) * (r - 1) + (r + 2,) * (r - 1) + (3,) + (2,) * q + (1,) * t
    u, v = r * r + r - 1, r * r + 2 * r
    b = tuple(range(r - 1))
    a = tuple(range(r - 1, 2 * r - 2))
    g = 2 * r - 2
    ordinary = tuple(range(g + 1, g + 1 + q))
    units = tuple(range(g + 1 + q, len(c)))
    columns = tuple(range(len(c)))
    passing = set(positive_rows(c, r, u, v))
    assert passing == set(predicted(c, a, b, g, ordinary, units))
    assert len(passing) == (2 * r - 1) * q + t
    graphs = {x: changes(c, x, passing) for x in passing}
    fixed = mask(columns[:q + 2 * r - 1])
    for x, graph in graphs.items():
        if x[g]:
            asked = mask((g,) + b + ordinary)
        elif sum(x[i] for i in a) == u - 1:
            asked = mask((g,) + a + b)
        else:
            asked = mask((g,) + a + ordinary)
        assert asked.bit_count() <= q + r
        assert sufficient(graph, asked)
        assert sufficient(graph, fixed)

    # Cost for the adversarial last type. Vary the omitted position of B
    # and the positive position of O independently. The enumeration above
    # checks that every hidden positive can transfer to a hidden zero.
    assert sum(x[g] == 3 for x in passing) == len(b) * len(ordinary)
    sequential = len(b) + len(ordinary) + 1
    assert sequential == q + r

    # Each checked first list represents all choices with the same group
    # sizes. For each reply, two vertices are adjacent if some passing input
    # admits a changing transfer on them. Any sufficient final hidden set
    # is independent. If every hidden vertex has at most t nonneighbors
    # including itself, this reply defeats every budget leaving t+1 hidden.
    types = (b, a, (g,), ordinary, units)
    limit = q + 2 * r - 2
    seen = 0
    for sizes in product(*(range(len(group) + 1) for group in types)):
        if sum(sizes) > limit:
            continue
        seen += 1
        first = tuple(i for group, count in zip(types, sizes) for i in group[:count])
        hidden = tuple(i for i in columns if i not in first)
        h = mask(hidden)
        groups = {}
        for x, graph in graphs.items():
            key = tuple(x[i] for i in first)
            groups.setdefault(key, []).append(graph)

        def defeats(graphs_for_reply):
            for i in hidden:
                neighbors = 0
                for graph in graphs_for_reply:
                    neighbors |= graph[i]
                if (h & ~neighbors).bit_count() > t:
                    return False
            return True

        assert any(defeats(group) for group in groups.values()), (r, q, t, sizes)
    print(r, q, t, len(c), len(passing), seen, sequential, limit + 1)


if __name__ == "__main__":
    print("r q t m passing first_list_types D B2")
    for case in CASES:
        check(*case)
