"""Synthetic eight-column family with sequential costs 4, 5, 4.

Python 3.10+ and standard library. Run with assertions enabled.
SPDX-License-Identifier: MIT
"""
import argparse
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
from math import comb, prod

from check_nine import Reads, measure, partitions, split, try_batches

MEDIUM = (8, 6, 4)
END = (2, 2, 1, 1)
COLS = range(8)
LETTERS = "ABCDEFGH"


def parameters(medium, t, z):
    b, c, d = medium
    if min(b-c-2, c-d-2, d-4, t, z) < 0:
        raise ValueError("need B >= C+2, C >= D+2, D >= 4 and t,z >= 0")
    r = sum(medium)-1
    return (r-2+t+z,)+medium+END, r+t, r+z


def census(medium, t, z):
    """Closed counts for any size. Only 128 subsets of the seven tail positions."""
    cap, _, _ = parameters(medium, t, z)
    passed = 33 + (33, 19, 0)[min(2, z)] + (3, 1, 0)[min(2, t)]
    low = (8, 1, 0)[min(2, z)]
    high = 0
    for k in range(8):
        for subset in combinations(cap[1:], k):
            room = 6-t-sum(subset)-k
            if room >= 0:
                high += (-1)**k * comb(room+7, 7)
    return passed, prod(w+1 for w in cap[1:])-low-high


def plan(x, cap, r, z):
    """Read only the columns used by the indicated branch."""
    m = r-x[0]
    if m >= 5:
        for i, j, k in ((1, 2, 3), (2, 1, 3), (3, 1, 2)):
            if cap[i] < m <= cap[i]+2:
                v = x[i]
                if m-v == 2:
                    return max(x[4], x[5]) == 2
                s = x[j]+x[k]
                return (m+1 >= cap[j]+cap[k] and s == m) or (m-v == 1 and s == 0)
        a = (0, x[1], x[2], x[3])
        return sum(a) == r or any(a[i]+a[j] == m and m+1 >= cap[i]+cap[j]
                                  for i, j in ((1, 2), (1, 3), (2, 3)))
    if m <= 2:
        return x[1]+x[2]+x[3]+z <= 1
    e, f = x[4], x[5]
    if m == 4:
        return z <= 1 and e+f == 4
    if z == 1:
        gh = x[6]+x[7]
        return max(e, f) == 2 and e+f+gh == 3
    return z == 0 and max(e, f) == 2


def move(x, i, j):
    y = list(x)
    y[i] -= 1
    y[j] += 1
    return tuple(y)


def sample(c, r):
    """Four passing rows for each of the three medium columns."""
    for i in (1, 2, 3):
        for j in (4, 5, 6, 7):
            x = [0]*8
            x[0], x[i], x[j] = r-1-c[i], c[i]+1-c[j], c[j]
            yield tuple(x)


def two_lists(c, r, yes, no):
    """Check the base transfers, retaining the same reply across all triples."""
    rows = set(sample(c, r))
    assert len(rows) == 12 and rows <= yes
    changes = {x: {frozenset((i, j)) for i in COLS for j in COLS
                   if i != j and x[i] and x[j] < c[j] and move(x, i, j) in no}
               for x in rows}
    counts = []
    for size in range(6):
        done = 0
        for first in combinations(COLS, size):
            groups = defaultdict(set)
            for x, pairs in changes.items():
                groups[tuple(x[i] for i in first)].update(pairs)
            triples = list(combinations([i for i in COLS if i not in first], 3))
            assert any(all(any(pair.issubset(h) for pair in pairs) for h in triples)
                       for pairs in groups.values()), first
            done += 1
        counts.append(done)
    assert counts == [1, 8, 28, 56, 70, 56]
    return sum(counts)


def fifth(r, yes, no):
    """Retain only 13 specified passing-to-failing transfers at z=1."""
    moves = {"H": "AC EB HB HD", "G": "AD AF EB EH GC", "F": "AC ED EH FB"}
    pairs = []
    for name, moves_for_name in moves.items():
        x = (r-3, 0, 0, 0, 2, int(name == "F"), int(name == "G"), int(name == "H"))
        assert x in yes
        for a, b in moves_for_name.split():
            y = move(x, LETTERS.index(a), LETTERS.index(b))
            assert y in no
            pairs.append((x, y))
    assert len(set(pairs)) == 13

    @cache
    def stuck(depth, remaining):
        if not depth or not remaining:
            return bool(remaining)
        for i in COLS:
            replies = defaultdict(list)
            for x, y in remaining:
                if x[i] == y[i]:
                    replies[x[i]].append((x, y))
            if not any(stuck(depth-1, tuple(group)) for group in replies.values()):
                return False
        return True

    assert stuck(4, tuple(pairs)) and not stuck(5, tuple(pairs))
    return len(pairs)


def check(t, z, *, medium=MEDIUM, detailed=False):
    c, r, v = parameters(medium, t, z)
    passed, failed = split(c, r, 3, 3, r, v)
    yes, no = set(passed), set(failed)
    counts = Counter()
    fixed = {}
    for label, rows in ((True, passed), (False, failed)):
        for x in rows:
            reads = Reads(x)
            assert plan(reads, c, r, z) == label, (medium, t, z, x)
            assert len(set(reads.path)) == len(reads.path)
            counts[len(reads.path)] += 1
            assert fixed.setdefault(x[:6], label) == label
    assert max(counts) == 4+(z == 1)
    assert two_lists(c, r, yes, no) == 219
    if z == 1:
        assert fifth(r, yes, no) == 13
    # The projection implementation allocates an array per possible
    # answer. Translate the large examples to their small equivalents.
    shift = max(0, t-7)
    small, short, second = parameters(medium, min(t, 7), min(z, 2))
    def recode(rows):
        return [(x[0]-shift,)+x[1:] for x in rows]

    coded = recode(passed), recode(failed)
    if small != c:
        assert coded == split(small, short, 3, 3, short, second)
    costs, first_cost, _, conflict = measure(small, *coded)
    assert costs == (3, 4+(z == 1), 6, 6, 6), (medium, t, z, costs)
    assert Counter(first_cost.values()) == {6: 88, 7: 167, 8: 1}
    assert conflict[63] == 0 and all(ok for mask, ok in conflict.items() if mask.bit_count() < 6)
    assert (len(yes), len(yes)+len(no)) == census(medium, t, z)
    if detailed:
        assert (len(yes), len(yes)+len(no)) == [(69, 10455), (55, 10462), (36, 10463)][z]
        if z == 1:
            assert counts == {3: 141, 4: 10253, 5: 68}
        data = partitions.tables(c, only=r)[r]
        bit = 1 << ((r-1)*sum(c[:3])+v-1)
        for label, rows in ((True, passed), (False, failed)):
            assert [tuple(x) for x, bits in data if bool(bits & bit) == label] == rows
        assert [partitions.strategy(c, data, r, v, b) for b in (5, 6)] == ["gap", "fixed"]
        assert try_batches(c, r, r, v, 5) is None and try_batches(c, r, r, v, 6) == ()
        print("z", z, "pass / feasible", len(yes), "/", len(yes)+len(no),
              "Cmax D B2 F P", costs, "path lengths", dict(sorted(counts.items())),
              "first-set costs", dict(sorted(Counter(first_cost.values()).items())), flush=True)
    return len(yes), len(yes)+len(no), costs


def direct(medium, t, z):
    """Independent Cartesian product and sorted row peaks, including all rejected rows."""
    cap, r, v = parameters(medium, t, z)
    yes = total = 0
    for tail in product(*(range(w+1) for w in cap[1:])):
        a = r-sum(tail)
        if not 0 <= a <= cap[0]:
            continue
        x = (a,)+tail
        passed = (sum(sorted(x)[-3:]) >= r and
                  sum(sorted(w-value for w, value in zip(cap, x))[-3:]) >= v)
        assert plan(x, cap, r, z) == passed, (medium, t, z, x)
        total += 1
        yes += passed
    assert (yes, total) == census(medium, t, z)
    return yes, total


def wide():
    cases = yes = total = 0
    for d, c, b in combinations(range(4, 14), 3):
        if b < c+2 or c < d+2:
            continue
        for t, z in ((0, 0), (0, 1), (0, 2), (1, 1), (2, 0), (5, 7), (11, 5)):
            passing, feasible = direct((b, c, d), t, z)
            if (b, c, d) == (13, 9, 6):
                assert check(t, z, medium=(b, c, d))[:2] == (passing, feasible)
            cases += 1
            yes += passing
            total += feasible
    assert (cases, yes, total) == (392, 19320, 10869554)
    print("Growing capacities:", cases, "settings,", yes, "passing,", total, "feasible.")


def main():
    if not __debug__:
        raise RuntimeError("Checks require assertions")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--full", action="store_true", help="also vary the three middle capacities")
    args = ap.parse_args()
    # For each fixed medium triple, clipping t at 7 and z at 2
    # preserves all reply partitions and labels. See FOUR.md.
    cases = {(t, z): check(t, z, detailed=(t == 0)) for t in range(8) for z in range(3)}
    assert check(10**12, 1) == cases[7, 1]
    assert check(10**12, 10**13) == cases[7, 2]
    print("24 representative settings plus two large parameters.",
          "219 first sets defeated per setting. 13 transfers defeat depth four at z=1.")
    if args.full:
        wide()


if __name__ == "__main__":
    main()
