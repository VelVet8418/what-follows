"""Synthetic rank-three ledgers on which every available round matters.

Python 3.10+, standard library, assertions enabled. Enumerate the original
labelled rows, then partition passing rows by their actual replies. In
each group a bounded-composition count detects a failing completion.
No search masks, transfer test or precomputed strategy are used.
SPDX-License-Identifier: MIT
"""
import argparse
from collections import defaultdict
from functools import cache
from itertools import combinations


def tables(c, r):
    if not c:
        if not r:
            yield ()
        return
    for a in range(max(0, r-sum(c[1:])), min(r, c[0])+1):
        for tail in tables(c[1:], r-a):
            yield (a,)+tail


def accepts(c, x, u, v):
    y = [w-a for w, a in zip(c, x)]
    return sum(sorted(x)[-3:]) >= u and sum(sorted(y)[-3:]) >= v


@cache
def ways(c, r):
    """Coefficient of z^r in the product of 1+...+z^w for w in c."""
    if r < 0 or r > sum(c):
        return 0
    if not c:
        return 1
    return sum(ways(c[1:], r-j) for j in range(min(c[0], r)+1))


class Replay:
    def __init__(self, c, r, u, v, rows=None, peaks=None):
        self.c = c
        self.r = r
        self.u = u
        self.v = v
        self.free = tuple(range(len(c)))
        self.rows = []
        self.total = 0
        for j, x in enumerate(tables(c, r) if rows is None else rows):
            self.total += 1
            yes = accepts(c, x, u, v) if peaks is None else peaks[j][0] >= u and peaks[j][1] >= v
            if yes:
                self.rows.append(x)
        assert self.total == ways(c, r)
        self.all = (1 << len(self.rows))-1
        self.by = [defaultdict(int) for _ in c]
        for j, x in enumerate(self.rows):
            for i, a in enumerate(x):
                self.by[i][a] |= 1 << j
        self.can = cache(self._can)
        self.count = cache(self._count)

    def _count(self, free, r):
        return ways(tuple(self.c[i] for i in free), r)

    def mixed(self, rows, free, r):
        if not rows:
            return False
        total = self.count(free, r)
        assert rows.bit_count() <= total
        return rows.bit_count() != total

    def split(self, rows, free, r, q):
        """Retain just the unresolved replies, allowing any list length."""
        groups = [((), rows, r)]
        for i in q:
            free = tuple(j for j in free if j != i)
            groups = [(a+(v,), g & mask, t-v) for a, g, t in groups
                      for v, mask in self.by[i].items() if self.mixed(g & mask, free, t-v)]
            if not groups:
                break
        return sorted(groups, key=lambda item: -item[1].bit_count())

    def works(self, rows, free, r, d, rounds, q):
        rest = tuple(j for j in free if j not in q)
        return all(self.can(child, rest, t, d-len(q), min(d-len(q), rounds-1))
                   for _, child, t in self.split(rows, free, r, q))

    def _can(self, rows, free, r, d, rounds):
        if not self.mixed(rows, free, r):
            return True
        if not d or not rounds:
            return False
        if d >= len(free)-1:
            return True
        # Query one at a time when unrestricted. Pad the sole remaining
        # list to full length. Otherwise test every positive list length.
        sizes = (1,) if rounds >= d else (d,) if rounds == 1 else range(1, d+1)
        return any(self.works(rows, free, r, d, rounds, q)
                   for size in sizes for q in combinations(free, size))

    def win(self, d, a):
        return self.can(self.all, self.free, self.r, d, min(a, d))

    def roots(self, d, size=1):
        return tuple(q for q in combinations(self.free, size)
                     if self.works(self.all, self.free, self.r, d, d, q))

    def clear(self):
        self.can.cache_clear()
        self.count.cache_clear()


# Capacities, R, U, V, feasible count, passing count, possible first queries.
EXAMPLES = (
    ((4, 3, 3, 2, 1), 4, 4, 8, 48, 26, 'BC'),
    ((5, 4, 3, 3, 2, 1), 9, 8, 9, 382, 25, 'CD'),
    ((6, 5, 4, 4, 3, 2, 2), 12, 10, 12, 3845, 202, 'CD'),
    ((6, 6, 6, 5, 5, 4, 3, 2), 16, 14, 16, 54260, 450, 'ABC'),
    ((8, 8, 7, 6, 5, 5, 4, 3, 2), 15, 14, 21, 206032, 862, 'G'),
)


def check(c, r, u, v, total, yes, roots, detail=False):
    g = Replay(c, r, u, v)
    assert (g.total, len(g.rows)) == (total, yes)
    d = len(c)-2
    # A shallower tree would fit in d-1 singleton lists. No strategy
    # costing d with fewer rounds can outperform one with d-1 rounds.
    assert g.win(d, d) and not g.win(d, d-1) and g.win(d+1, 1)
    starts = g.roots(d)
    assert ''.join(chr(65+i) for i, in starts) == roots
    assert not g.roots(d, 2)
    profile = (d+1,)*(d-1)+(d,)
    print(c, r, u, v, 'pass', yes, 'of', total, 'D', d, 'batches', profile,
          'roots', roots, 'states', g.can.cache_info().currsize, flush=True)
    if detail:
        for i, in starts:
            free = tuple(j for j in g.free if j != i)
            for (a,), rows, t in g.split(g.all, g.free, r, (i,)):
                possible = ''.join(chr(65+j) for j in free
                                   if g.works(rows, free, t, d-1, d-1, (j,)))
                print(chr(65+i), a, 'group', g.count(free, t), 'next', possible,
                      'must delay', not g.can(rows, free, t, d-1, d-2))
    g.clear()


def main():
    if not __debug__:
        raise RuntimeError('Use Python without -O.')
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--full', action='store_true')
    ap.add_argument('--detail', action='store_true')
    args = ap.parse_args()
    for case in (EXAMPLES if args.full else EXAMPLES[:3]):
        check(*case, detail=args.detail)
    print('PASS')


if __name__ == '__main__':
    main()
