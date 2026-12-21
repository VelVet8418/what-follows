"""Recheck the synthetic deletion grids by explicit reply partitions.

Run python -B check_partitions.py from this directory. Python 3.10+,
standard library, no project imports. See CHECKS.md for the scope.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from operator import itemgetter


BASE = (6, 6, 5, 5, 3, 2, 2, 1, 1, 1)


def tables(c, only=None):
    """All feasible first rows in lexical order, labelled at all thresholds."""
    a = sum(c[:3])
    # Bit u*a+v means that both top-three sums exceed strict caps u,v.
    masks = {(i, j): sum(((1 << j) - 1) << (u * a) for u in range(i))
             for i in range(a + 1) for j in range(a + 1)}
    data = defaultdict(list)
    half = sum(c) // 2
    for row in product(*(range(w + 1) for w in c)):
        r = sum(row)
        if r == 0 or r > half or (only is not None and r != only):
            continue
        x = sum(sorted(row)[-3:])
        y = sum(sorted(w - z for w, z in zip(c, row))[-3:])
        data[r].append((bytes(row), masks[x, y]))
    return data


def candidates(c, r, data):
    """Compute the sufficient prefix P and retain D <= P-2 with P >= 5."""
    n = len(c)
    a = sum(c[:3])
    changes = [0] * (n + 1)
    # Rows agreeing on a prefix form an interval. When both labels occur
    # inside it, two adjacent rows in that interval have opposite labels.
    for (x, s), (y, t) in zip(data, data[1:]):
        if s != t:
            j = next(j for j in range(n) if x[j] != y[j])
            changes[j + 1] |= s ^ t
    assert not changes[n]  # The last column is forced by the total.
    rows, labels = zip(*data)

    def defeated(targets, depth):
        """Bits for which every next column admits a defeating reply."""
        @lru_cache(maxsize=26000)
        def visit(free, ids):
            if len(ids) <= 1:
                return 0
            high = low = labels[ids[0]]
            for i in ids:
                high |= labels[i]
                low &= labels[i]
                if (high ^ low) & targets == targets:
                    break
            undecided = (high ^ low) & targets
            if not undecided or n - len(free) == depth:
                return undecided
            previous = None
            for j in free:
                # Still-hidden columns of equal capacity are interchangeable.
                if c[j] == previous:
                    continue
                previous = c[j]
                answers = [[] for _ in range(c[j] + 1)]
                for i in ids:
                    answers[rows[i][j]].append(i)
                others = tuple(k for k in free if k != j)
                losing = 0
                for group in sorted(answers, key=len, reverse=True):
                    if len(group) < 2:
                        break
                    losing |= visit(others, tuple(group))
                    if losing & undecided == undecided:
                        break
                undecided &= losing
                if not undecided:
                    break
            return undecided

        result = visit(tuple(range(n)), tuple(range(len(rows))))
        visit.cache_clear()
        return result

    seen = 0
    for p in range(n - 1, 4, -1):
        possible = changes[p] & ~seen
        seen |= changes[p]
        # First reject instances insoluble in p-2. At smaller budgets
        # any newly defeated instance has exact depth one more.
        for depth in range(p - 2, -1, -1):
            if not possible:
                break
            lost = defeated(possible, depth)
            possible &= ~lost
            if depth < p - 2:
                while lost:
                    bit = lost & -lost
                    u, v = divmod(bit.bit_length() - 1, a)
                    yield r, u + 1, v + 1, p, depth + 1
                    lost ^= bit
        assert not possible


def strategy(c, data, u, v, budget):
    """Test two lists by agreement on observed entries, without transfers."""
    bit = 1 << ((u - 1) * sum(c[:3]) + v - 1)
    passing = [x for x, label in data if label & bit]
    failing = [x for x, label in data if not label & bit]
    assert passing and failing
    columns = range(len(c))
    ambiguous = {}
    for q in combinations(columns, budget):
        read = itemgetter(*q)
        negative = {read(x) for x in failing}
        conflict = [x for x in passing if read(x) in negative]
        if not conflict:
            return 'fixed'
        ambiguous[frozenset(q)] = conflict

    # For a first set S, a defeating reply must occur on ambiguous rows
    # for every budget-sized total set Q containing S. Lists can be padded.
    for size in range(1, budget):
        for first in combinations(columns, size):
            read = itemgetter(*first)
            bad = None
            for q, conflict in ambiguous.items():
                if not q.issuperset(first):
                    continue
                replies = {read(x) for x in conflict}
                bad = replies if bad is None else bad & replies
                if not bad:
                    return 'followup'
    return 'gap'


def verify(m):
    counts = Counter()
    for c in sorted(set(combinations(BASE, m))):
        data = tables(c)
        counts['vectors'] += 1
        counts['grid'] += len(data) * sum(c[:3])**2
        counts['rows'] += sum(map(len, data.values()))
        for r, entries in data.items():
            for _, u, v, p, d in candidates(c, r, entries):
                category = 'shallow' if d <= 2 else strategy(c, entries, u, v, d + 1)
                assert category != 'gap', (c, r, u, v, p, d)
                counts[category] += 1
        del data
    print(m, dict(counts), flush=True)
    return counts


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Checks require assertions')
    control = tables(BASE, only=11)[11]
    assert len(control) == 24452
    assert (11, 11, 15, 7, 5) in candidates(BASE, 11, control)
    assert strategy(BASE, control, 11, 15, 6) == 'gap'
    assert strategy(BASE, control, 11, 15, 7) == 'fixed'
    print('Ten-column positive control passed.', flush=True)
    expected = {
        7: (27, 70755, 187424, 4, 68, 7),
        8: (14, 46008, 308349, 4, 51, 10),
        9: (5, 19801, 365715, 0, 29, 10),
    }
    keys = ('vectors', 'grid', 'rows', 'shallow', 'fixed', 'followup')
    for n, totals in expected.items():
        result = verify(n)
        assert tuple(result[key] for key in keys) == totals, (n, result)
    print('All deletion grids matched by reply partitions.')
