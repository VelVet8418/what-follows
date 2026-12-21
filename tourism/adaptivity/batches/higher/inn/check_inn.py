"""Exact finite cross-checks for the fictional inn. Python 3.10+, offline."""
import argparse
from functools import lru_cache
from itertools import combinations, product


def require(ok, message):
    if not ok:
        raise AssertionError(message)


def ledgers(caps, floor=0):
    return product(*(range(floor, k + 1) for k in caps))


def count_inn():
    # Keep a separate implementation from the browser's report matrix.
    for sat, expected in [(2, (3, 3, 3, 0)), (3, (6, 6, 6, 1))]:
        counts = [0] * 4
        rows = list(ledgers((4, sat, 3, 4), 1))
        for f, s, u, m in rows:
            a = f + s + u == 8
            b = s + u + m == 8
            c = f + u + m == 8
            for i, ok in enumerate((a and b, a and c, b and c, a and b and c)):
                counts[i] += ok
            if sat == 2 and a and b:
                require(f + u + m >= 9, 'Third slip too small')
            if a and b and c:
                require((f, s, u, m) == (3, 3, 2, 3), 'Unexpected repair')
        require(tuple(counts) == expected, 'Ledger counts')
        print(f'Saturday limit {sat}, {len(rows)} synthetic rows. AB, AC, BC, ABC = {counts}')


def covers(edges, m):
    # Find every inclusion-minimal transversal, using subsets in size order.
    minimal = []
    for size in range(m + 1):
        for subset in combinations(range(m), size):
            hit = set(subset)
            if any(t <= hit for t in minimal):
                continue
            if all(hit & e for e in edges):
                minimal.append(hit)
    return all(len(t & e) == 1 for t in minimal for e in edges)


@lru_cache(maxsize=None)
def read_once(used):
    """Generate minterm families of all positive AND/OR trees on this support."""
    if len(used) == 1:
        return {frozenset([used])}
    results = set()
    first = min(used)
    for n in range(len(used) - 1):
        for extra in combinations(sorted(used - {first}), n):
            left = frozenset((first, *extra))
            for a, b in product(read_once(left), read_once(used - left)):
                results.add(a | b)
                results.add(frozenset(x | y for x in a for y in b))
    return results


def compare(m, rank):
    # Bit j denotes a report. For each c, enumerate possible allocations
    # x <= c and record every subfamily receiving the same positive sum.
    edges = [frozenset(e) for e in combinations(range(m), rank)]
    size = 1 << len(edges)
    good = [True] * size
    for c in ledgers([2] * m):
        feasible = [set() for _ in range(2 * rank + 1)]
        for x in ledgers(c):
            groups = [0] * len(feasible)
            for j, edge in enumerate(edges):
                groups[sum(x[i] for i in edge)] |= 1 << j
            for n, mask in enumerate(groups):
                if n and mask:
                    feasible[n].add(mask)
        sums = [sum(c[i] for i in e) for e in edges]
        for n in range(1, max(sums) + 1):
            allowed = sum(1 << j for j, cap in enumerate(sums) if cap >= n)
            if allowed in feasible[n]:
                continue
            family = allowed
            while family:
                if good[family] and not any(family & b == family for b in feasible[n]):
                    good[family] = False
                family = (family - 1) & allowed
    for mask in range(1, size):
        es = [e for j, e in enumerate(edges) if (mask >> j) & 1]
        tree = frozenset(es) in read_once(frozenset().union(*es))
        require(covers(es, m) == good[mask] == tree, (m, rank, mask))
        if len(es) <= 2:
            require(good[mask], 'Two reports should always work')
    return size - 1, sum(good[1:])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full', action='store_true', help='include sets on five positions')
    limit = 5 if parser.parse_args().full else 4
    count_inn()
    checks = [compare(m, k) for m in range(1, limit + 1) for k in range(1, m + 1)]
    total, passed = map(sum, zip(*checks))
    require((total, passed) == ((2223, 335) if limit == 5 else (114, 73)), (total, passed))
    print(f'{total} nonempty uniform families on 1..{limit} labelled positions, {passed} passed all three tests.')
