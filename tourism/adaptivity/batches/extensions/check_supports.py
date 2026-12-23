"""Rank three, exact first total, and disjoint witnesses. Python 3.10+.

Check the finite implication in SUPPORTS.md. Each bit in a strategy mask
denotes a family of triples. No limits on capacities or totals enter this
calculation. Run replay_supports.py for a separate scalar implementation.
All examples are synthetic.
SPDX-License-Identifier: MIT
"""
from collections import Counter
from functools import cache
from itertools import combinations


# Number of nonempty families before applying any tree constraints.
FAMILIES = {6: 1376, 7: 10872, 8: 89399}

# Counts passing the necessary depth test, in increasing order of the
# number of unit columns t = 0, ..., m-d-2.
SURVIVORS = {(6, 3): (85, 85),
             (7, 3): (20, 20, 20), (7, 4): (874, 962),
             (8, 3): (20, 20, 20, 20), (8, 4): (417, 417, 465),
             (8, 5): (7429, 10091)}


def choose(mask, k):
    positions = (1 << i for i in range(mask.bit_length()) if (mask >> i) & 1)
    return tuple(map(sum, combinations(positions, k)))


def ideals(n):
    """Append a triple only after all its immediate predecessors."""
    triples = list(combinations(range(n), 3))
    families = [0]
    for i, a in enumerate(triples):
        needs = sum(1 << triples.index(a[:j] + (v-1,) + a[j+1:])
                    for j, v in enumerate(a) if v and (not j or a[j-1] < v-1))
        families += [f | (1 << i) for f in families if f & needs == needs]
    return choose((1 << n) - 1, 3), families


def catalog(n):
    triples, first = ideals(n)
    six, second = ideals(6)
    all_cols = (1 << n) - 1
    # The first three positions outside e belong to the first six.
    view = [six.index(choose(all_cols ^ e, 3)[0]) for e in triples]
    complements = {sum(1 << j for j, i in enumerate(view) if (f >> i) & 1)
                   for f in second}
    families = sorted({x & y for x in first for y in complements} - {0})
    assert len(families) == FAMILIES[n]
    return triples, families


def transpose(triples, families):
    """Bit j of member[e] says whether family j contains triple e."""
    member = {}
    for i, e in enumerate(triples):
        flags = bytearray((len(families)+7) // 8)
        for j, f in enumerate(families):
            if (f >> i) & 1:
                flags[j >> 3] |= 1 << (j & 7)
        member[e] = int.from_bytes(flags, "little")
    return member


def check(n, d, t, member, families):
    """Return a map from each surviving family to its first plan size.

    An entry with value None would be unresolved. Only the depth test
    is necessary. The two-list test is sufficient.
    """
    all_cols = (1 << n) - 1
    full = (1 << len(families)) - 1
    units = all_cols ^ ((1 << (n-t)) - 1)
    h = n-d-1
    assert 0 <= t < h and 2 <= h <= n-4

    @cache
    def last(pair, free, hidden):
        """Two positives seen. Require p <= b and min(q,N-q) <= b."""
        size = free.bit_count()
        b = size - hidden
        assert 0 <= b < size
        # Entry j records where at least j candidate positions exist.
        all_q = [full] + [0]*size
        large_p = [full] + [0]*size
        for i in choose(free, 1):
            flag = member[pair | i]
            for j in range(size, 0, -1):
                all_q[j] |= all_q[j-1] & flag
                if not i & units:
                    large_p[j] |= large_p[j-1] & flag
        return (full ^ large_p[b+1]) & ((full ^ all_q[b+1]) | all_q[hidden])

    @cache
    def tree(seen, free):
        count = seen.bit_count()
        if count == 2:
            return last(seen, free, h+1)
        if free.bit_count() == h+1:
            if not count and h+1 == 3:
                return full
            ok = full
            for e in choose(free, 3-count):
                ok &= ~member[seen | e]
            return ok
        ok = 0
        for i in choose(free, 1):
            ok |= tree(seen, free ^ i) & tree(seen | i, free ^ i)
        return ok

    def enough(first, live):
        free = all_cols ^ first
        for pair in choose(first, 2):
            live &= last(pair, free, h)
        for seen in (0,) + choose(first, 1):
            # A single choice of hidden positions must work for every
            # surviving support with this pattern of first positives.
            unresolved = live
            for hidden in choose(free, h):
                bad = 0
                for e in choose(free, 3-seen.bit_count()):
                    if e & hidden and e & hidden != hidden:
                        bad |= member[seen | e]
                unresolved &= bad
                if not unresolved:
                    break
            live ^= unresolved
            if not live:
                break
        return live

    def record(mask, value):
        while mask:
            bit = mask & -mask
            answer[families[bit.bit_length()-1]] = value
            mask ^= bit

    answer = {}
    remaining = tree(0, all_cols)
    for size in range(d+2):
        for first in choose(all_cols, size):
            covered = enough(first, remaining)
            record(covered, size)
            remaining ^= covered
            if not remaining:
                break
        if not remaining:
            break
    record(remaining, None)
    tree.cache_clear()
    last.cache_clear()
    return answer


def controls():
    for n in (8, 9):
        capacities = (6, 5, 5, 3, 3, 2, 2, 1, 1)[:n]
        assert 11 + 12 > sum(capacities[:5])
        triples = choose((1 << n)-1, 3)
        family = 0
        for i, e in enumerate(triples):
            inside = [w for j, w in enumerate(capacities) if (e >> j) & 1]
            outside = [w for j, w in enumerate(capacities) if not (e >> j) & 1]
            if sum(inside) >= 11 and sum(outside[:3]) >= 12:
                family |= 1 << i
        assert family.bit_count() == n+2
        member = transpose(triples, [family])
        assert check(n, 4, n-7, member, [family]) == {}
        expected = 1 if n == 8 else None
        assert check(n, 5, n-7, member, [family]) == {family: expected}
    print("Controls: eight columns covered with one first query. Nine remain unresolved.")


def main():
    if not __debug__:
        raise RuntimeError("Checks require assertions")
    controls()
    for n in (6, 7, 8):
        triples, codes = catalog(n)
        member = transpose(triples, codes)
        print("Columns", n, "nonempty families", len(codes))
        for d in range(3, n-2):
            for t in range(n-d-1):
                plans = check(n, d, t, member, codes)
                assert len(plans) == SURVIVORS[n, d][t]
                assert None not in plans.values()
                print("D", d, "units", t, "retained", len(plans),
                      "first-list sizes", dict(sorted(Counter(plans.values()).items())))


if __name__ == "__main__":
    main()
