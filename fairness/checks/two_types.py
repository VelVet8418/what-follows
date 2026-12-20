"""Construction and synthetic tests for at most two types of allowable pairs.

Python 3.10+. Run python -B checks/two_types.py from fairness/ to test
the exchange path and constructor with small, exhaustive matchings. Pass
--networkx to use the polynomial weighted matching implementation instead.
The default tests require only the standard library.
"""
from argparse import ArgumentParser
from fractions import Fraction
from itertools import combinations, product


def edge(u, v):
    return (min(u, v), max(u, v))


def to_outer(pairs):
    """Each edge maps to 1 for type A and 0 for type B."""
    m = dict(pairs)
    yield dict(m)
    for u in range(len(m)):
        v = 2 * len(m) - 1 - u
        if (u, v) in m:
            continue
        y = next(b for a, b in m if a == u)
        x = next(a for a, b in m if b == v)
        c = m.pop((x, v))
        del m[u, y]
        m[u, v] = c
        m[edge(x, y)] = c
        yield dict(m)


def between(low, high):
    """Uncapacitated path. Only the chosen output needs to fit capacities."""
    left, right = list(to_outer(low)), list(to_outer(high))
    yield from left
    middle = dict(left[-1])
    for e, c in right[-1].items():
        if middle[e] != c:
            middle[e] = c
            yield dict(middle)
    yield from reversed(right[:-1])


def weighted_extremes(d, A, B):
    """Two maximum-weight, maximum-cardinality matching calls on 2d vertices."""
    import networkx as nx
    graph = nx.Graph()
    graph.add_nodes_from(range(2 * d))
    for e in sorted(A | B):
        graph.add_edge(*e, red=int(e in A), blue=int(e in B))
    low = nx.max_weight_matching(graph, maxcardinality=True, weight='blue')
    if len(low) != d:
        return None
    high = nx.max_weight_matching(graph, maxcardinality=True, weight='red')
    return ({edge(u, v): int(edge(u, v) not in B) for u, v in low},
            {edge(u, v): int(edge(u, v) in A) for u, v in high})


def find_two_type_word(rows, two_rounds=False, *, solver=weighted_extremes):
    """Return a 1-based labelled schedule or None. Invalid input raises ValueError.

    The score rows may differ at any ranks. Distinct rows with the same feasible
    edges count as one type. The two-round variant requires m=2n. By default
    this calls NetworkX. Use solver=small_extremes only for tiny inputs.
    """
    n = len(rows)
    if n < 2:
        raise ValueError('Need two or more agents')
    m = len(rows[0])
    if not n < m <= 2 * n or (two_rounds and m != 2 * n):
        raise ValueError('Length outside the theorem')
    s, d = 2 * n - m, m - n - 1
    b = s + 1  # First internal index in a 0-based word
    groups = {}
    failures = 0
    for owner, row in enumerate(rows, 1):
        if len(row) != m or any(type(x) not in (int, Fraction) for x in row):
            raise ValueError('Need rank scores in integers or fractions')
        if row[-1] <= 0 or any(t <= q for t, q in zip(row, row[1:])):
            raise ValueError('Scores must be positive and strictly decreasing')
        failures += int(row[1] + row[2] <= row[0])
        allowed = frozenset((p, q) for p, q in combinations(range(2 * d), 2)
                            if (not two_rounds or p < d <= q)
                            and row[b + p] + row[b + q] >= row[0])
        groups.setdefault(allowed, []).append(owner)
    if d and failures > s:
        raise ValueError('The exceptional-row allowance is exceeded')
    if len(groups) > 2:
        raise ValueError('More than two distinct pair-eligibility graphs')
    (A, red), (B, blue) = (list(groups.items()) + [(frozenset(), [])])[:2]
    extremes = solver(d, A, B)
    if extremes is None:
        return None
    low, high = extremes
    want = max(d - len(blue), sum(low.values()))
    if want > min(len(red), sum(high.values())):
        return None
    chosen = next(m for m in between(low, high) if sum(m.values()) == want)
    interior = [None] * (2 * d)
    for (u, v), c in chosen.items():
        interior[u] = interior[v] = (red if c else blue).pop()
    leftovers = red + blue
    exempt = leftovers.pop()
    return (*leftovers, exempt, *interior, exempt)


def shifted_graphs(vertices):
    """All down-sets of unordered pairs on an ordered vertex set."""
    if len(vertices) < 2:
        yield frozenset()
        return
    # Either last vertex is isolated, or first vertex is universal.
    yield from shifted_graphs(vertices[:-1])
    star = {(vertices[0], v) for v in vertices[1:]}
    for rest in shifted_graphs(vertices[1:]):
        yield frozenset(star | rest)


def matchings(vertices):
    if not vertices:
        yield ()
        return
    first, *others = vertices
    for i, last in enumerate(others):
        for tail in matchings(others[:i] + others[i + 1:]):
            yield ((first, last),) + tail


def brute_extremes(all_pairs, A, B):
    """Enumerate every eligible colouring, without a path or an interval test."""
    counts, minimum, maximum = set(), None, None
    for pairs in all_pairs:
        if not all(e in A or e in B for e in pairs):
            continue
        options = [([1] if e in A else []) + ([0] if e in B else []) for e in pairs]
        for choices in product(*options):
            count = sum(choices)
            if not counts or count < minimum:
                minimum, low = count, dict(zip(pairs, choices))
            if not counts or count > maximum:
                maximum, high = count, dict(zip(pairs, choices))
            counts.add(count)
    return counts, (low, high) if counts else None


def small_extremes(d, A, B):
    """Exhaustive standard-library alternative for small examples only."""
    return brute_extremes(matchings(tuple(range(2 * d))), A, B)[1]


def check_small_graphs(networkx):
    for two_rounds in (False, True):
        checked = feasible = 0
        for d in range(5):
            vertices = tuple(range(2 * d))
            graphs = list(shifted_graphs(vertices))
            if two_rounds:
                graphs = [frozenset((u, v) for u, v in g if u < d <= v) for g in graphs]
            tables = list(matchings(vertices))
            for A, B in product(graphs, repeat=2):
                counts, extremes = brute_extremes(tables, A, B)
                checked += 1
                if networkx:
                    extremes = weighted_extremes(d, A, B)
                if bool(counts) != (extremes is not None):
                    raise AssertionError((A, B, counts, extremes))
                if not counts:
                    continue
                feasible += 1
                low, high = extremes
                lo, hi = sum(low.values()), sum(high.values())
                if counts != set(range(lo, hi + 1)):
                    raise AssertionError((A, B, counts, lo, hi))
                previous, reached = lo, set()
                for matching in between(low, high):
                    count = sum(matching.values())
                    valid = sorted(t for e in matching for t in e) == list(vertices)
                    valid &= all(e in (A if c else B) for e, c in matching.items())
                    if not valid or abs(previous - count) > 1:
                        raise AssertionError((A, B, matching))
                    reached.add(count)
                    previous = count
                if counts != reached:
                    raise AssertionError((A, B, counts, reached))
        print('Cross-round restriction:', two_rounds,
              'input pairs of shifted graphs:', checked,
              'uncapacitated feasibility:', feasible)


def test_constructor(solver=small_extremes):
    if __package__:
        from .independent_checks import universal_by_play
    else:
        from independent_checks import universal_by_play
    steep = (100, 64, 40, 30, 20, 10)
    flat = (10, 9, 8, 7, 6, 5)
    checks = 0
    for n, m in [(2, 3), (2, 4), (3, 4), (3, 5), (3, 6)]:
        borda = tuple(range(m, 0, -1))
        exceptional = tuple(3 ** t for t in reversed(range(m)))
        options = [steep[:m], flat[:m], borda, exceptional]
        for hard, easy in combinations(options, 2):
            for number in range(n + 1):
                rows = (hard,) * number + (easy,) * (n - number)
                if m >= n + 2 and rows.count(exceptional) > 2 * n - m:
                    continue
                words = product(range(1, n + 1), repeat=m)
                valid = {w for w in words if universal_by_play(w, rows)}
                for rounds in ((False, True) if m == 2 * n else (False,)):
                    chosen = find_two_type_word(rows, rounds, solver=solver)
                    winners = ({w for w in valid if len(set(w[:n])) == len(set(w[n:])) == n}
                               if rounds else valid)
                    if (winners and chosen not in winners) or (not winners and chosen is not None):
                        raise AssertionError((rows, rounds, winners, chosen))
                    checks += 1
    print('End-to-end comparisons with direct sincere play:', checks)
    print('Three-agent output:', find_two_type_word((steep, steep, flat), solver=solver))
    print('Three-agent two-round output:',
          find_two_type_word((steep, steep, flat), True, solver=solver))


def check_three_type_example():
    """Check all colour vectors from the cautionary example in Section 5."""
    scores = (20, 16, 14, 10)
    tops = (35, 30, 24)
    vectors = set()
    for pairs in matchings(tuple(range(4))):
        for colours in product(range(3), repeat=2):
            if all(scores[u] + scores[v] >= tops[c] for (u, v), c in zip(pairs, colours)):
                vectors.add(tuple(colours.count(i) for i in range(3)))
    if vectors != {(0, 2, 0), (1, 0, 1), (0, 0, 2), (0, 1, 1)}:
        raise AssertionError(vectors)
    print('Three-type example, attainable colour counts:', sorted(vectors))


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--networkx', action='store_true',
                        help='Use the optional NetworkX weighted matching solver')
    using_nx = parser.parse_args().networkx
    if using_nx:
        import networkx as nx
        print('NetworkX', nx.__version__)
    else:
        print('Standard-library exhaustive matching on small inputs')
    test_constructor(weighted_extremes if using_nx else small_extremes)
    check_three_type_example()
    check_small_graphs(using_nx)
    print('All interval and matching-path checks passed.')
