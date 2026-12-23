"""Second replay of the support calculation, one family at a time.

Run without arguments to compare every surviving family and its minimum
first-list size with check_supports.py. No data files, Python 3.10+.
SPDX-License-Identifier: MIT
"""
from functools import lru_cache
from itertools import combinations


def bits(mask):
    while mask:
        i = mask & -mask
        yield i
        mask -= i


def lists(mask, length):
    for choice in combinations(bits(mask), length):
        yield sum(choice)


def ideals(positions):
    """Forbid an entire upper cone when an element is left out."""
    triples = list(combinations(bits(positions), 3))
    above = [sum(1 << j for j, b in enumerate(triples)
                 if all(v <= w for v, w in zip(a, b))) for a in triples]

    def generate(todo, taken):
        if not todo:
            yield taken
        else:
            first = todo & -todo
            yield from generate(todo ^ first, taken | first)
            yield from generate(todo & ~above[first.bit_length()-1], taken)

    return list(map(sum, triples)), tuple(generate((1 << len(triples))-1, 0))


def families(positions):
    triples, left = ideals(positions)
    six, right = ideals(63)
    index = [six.index(next(lists(positions ^ e, 3))) for e in triples]
    required = [sum(1 << j for j, i in enumerate(index) if (f >> i) & 1) for f in right]
    return triples, sorted({a & b for a in left for b in required} - {0})


def replay(n, d, t, triples, codes):
    positions = (1 << n) - 1
    units = positions ^ ((1 << (n-t)) - 1)
    h = n-d-1

    def last(free, live, left):
        candidates = sum(live)
        p = (candidates & ~units).bit_count()
        q = len(live)
        return max(p, min(q, free.bit_count()-q)) <= left

    @lru_cache(maxsize=100000)
    def tree(free, live, rank):
        if not live or free.bit_count() == rank:
            return True
        left = free.bit_count() - h - 1
        if rank == 1:
            return last(free, live, left)
        if not left:
            return False
        for i in bits(free):
            yes = tuple(e ^ i for e in live if e & i)
            if tree(free ^ i, yes, rank-1):
                no = tuple(e for e in live if not e & i)
                if tree(free ^ i, no, rank):
                    return True
        return False

    def enough(first, family):
        free = positions ^ first
        groups = {}
        for e in family:
            groups.setdefault(e & first, []).append(e & free)
        for observed, live in groups.items():
            if observed.bit_count() == 3:
                continue
            if observed.bit_count() == 2:
                if not last(free, live, free.bit_count() - h):
                    return False
                continue
            # Two hidden positions may be grouped iff their incidence
            # columns agree across the remaining supports.
            classes = [free]
            for e in live:
                classes = [part for group in classes for part in (group & e, group & ~e)
                           if part.bit_count() >= h]
                if not classes:
                    return False
        return True

    plans = [a for k in range(d+2) for a in lists(positions, k)]
    answer = {}
    for code in codes:
        family = tuple(triples[b.bit_length()-1] for b in bits(code))
        if tree(positions, family, 3):
            answer[code] = next((s.bit_count() for s in plans if enough(s, family)), None)
    tree.cache_clear()
    return answer


def main():
    if not __debug__:
        raise RuntimeError("Checks require assertions")
    import check_supports as parallel
    for n in (6, 7, 8):
        triples, codes = families((1 << n)-1)
        # Compare the full catalog, then the result for each family.
        assert (tuple(triples), codes) == parallel.catalog(n)
        member = parallel.transpose(triples, codes)
        for d in range(3, n-2):
            for t in range(n-d-1):
                result = replay(n, d, t, triples, codes)
                assert None not in result.values()
                assert result == parallel.check(n, d, t, member, codes)
                print(n, d, t, "families", len(codes), "plans", len(result), flush=True)


if __name__ == "__main__":
    main()
