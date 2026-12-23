"""Replay the synthetic eight-column equality example. Python 3.10+.

The projection, partition and transfer checks use the full input space.
The short two-batch certificate uses just nineteen positive rows.
SPDX-License-Identifier: MIT
"""
from collections import Counter
from itertools import combinations
from math import comb

from check_nine import Reads, measure, partitions, split, try_batches

CAP = (9, 7, 7, 6, 3, 2, 2, 1)
R = U = 13
V = 19
SAMPLE = (
    (0, 0, 5, 6, 0, 0, 2, 0),
    (0, 0, 5, 6, 0, 2, 0, 0),
    (0, 0, 6, 5, 0, 0, 2, 0),
    (0, 0, 6, 5, 0, 2, 0, 0),
    (0, 0, 6, 6, 0, 0, 0, 1),
    (0, 0, 7, 3, 3, 0, 0, 0),
    (0, 4, 0, 6, 3, 0, 0, 0),
    (0, 6, 0, 5, 0, 0, 2, 0),
    (0, 6, 0, 5, 0, 2, 0, 0),
    (0, 6, 0, 6, 0, 0, 0, 1),
    (0, 7, 0, 5, 0, 0, 0, 1),
    (0, 7, 3, 0, 3, 0, 0, 0),
    (3, 7, 0, 0, 3, 0, 0, 0),
    (4, 0, 0, 6, 3, 0, 0, 0),
    (8, 0, 0, 0, 3, 0, 2, 0),
    (8, 0, 0, 0, 3, 2, 0, 0),
    (9, 0, 0, 0, 0, 2, 2, 0),
    (9, 0, 0, 0, 2, 0, 2, 0),
    (9, 0, 0, 0, 3, 0, 0, 1),
)


def sequential(x, t=0, z=0):
    """Only read the five columns on the current path."""
    d = x[3]
    if d <= 2:
        a, e = x[0], x[4]
        if a in (0, 3+t):
            b, c = x[1], x[2]
            return d == 0 and e == 3 and max(b, c) == 7+t+z and a+b+c == 10+2*t+z
        f, g = x[5], x[6]
        return ((d <= 1 and a == 9+2*t+z and e == 3)
                or (d == 0 and ((a+e == 11+2*t+z and max(f, g) == 2)
                                or (a == 9+2*t+z and e == 0 and f+g == 4))))
    b, c = x[1], x[2]
    zero = min(b, c) == 0
    if zero and d+b+c == 11+2*t+z:
        f, g = x[5], x[6]
        return max(f, g) == 2
    a, e = x[0], x[4]
    return zero and ((d+b+c >= 12+2*t+z and a == e == 0)
                     or (d+b+c == 10+2*t+z and e == 3 and d in (3+t, 6+t))
                     or (d == 6+t and a == 4+t+z and e == 3))


def passes(c, t, z, x):
    assert len(x) == 8 and all(0 <= v <= w for v, w in zip(x, c)) and sum(x) == R+2*t+z
    y = [w-v for v, w in zip(x, c)]
    label = sum(sorted(x)[-3:]) >= U+2*t+z and sum(sorted(y)[-3:]) >= V+3*t+2*z
    reads = Reads(x)
    assert sequential(reads, t, z) == label and len(set(reads.path)) == 5, (t, z, x)
    return label


def lift(x, t, z):
    """Entrywise extension on the 46 passing rows, including all 19 samples."""
    def growth(i, v):
        a = 2 if i == 0 and v >= 8 else int(i < 4 and v >= 2)
        b = int(i < 3 and v >= 4)
        return a*t + b*z

    return tuple(v + growth(i, v) for i, v in enumerate(x))


def adversary(passed, failed=None, *, c=CAP, t=0, z=0):
    """For each first set one reply must work for every possible hidden pair."""
    sample = {lift(x, t, z) for x in SAMPLE}
    assert len(sample) == 19 and sample <= set(passed)
    negative = set(failed) if failed is not None else None
    cols = range(8)
    changes = {}
    for x in sample:
        pairs = set()
        for i in cols:
            for j in cols:
                if i != j and x[i] and x[j] < c[j]:
                    y = list(x)
                    y[i] -= 1
                    y[j] += 1
                    changed = not passes(c, t, z, y)
                    if negative is not None:
                        assert changed == (tuple(y) in negative)
                    if changed:
                        pairs.add(tuple(sorted((i, j))))
        changes[x] = pairs
    counts = []
    for size in range(7):
        found = 0
        for first in combinations(cols, size):
            replies = {}
            for x, pairs in changes.items():
                reply = tuple(x[i] for i in first)
                replies.setdefault(reply, set()).update(pairs)
            hidden = set(combinations([i for i in cols if i not in first], 2))
            assert any(hidden <= pairs for pairs in replies.values()), first
            found += 1
        counts.append(found)
    assert counts == [1, 8, 28, 56, 70, 56, 28]
    return sum(counts)


def sparse(c, r):
    """A passing row uses at most three positions. Force each selected entry positive."""
    def fill(indices, left):
        if not indices:
            if not left:
                yield tuple(x)
            return
        i, *rest = indices
        lo = max(1, left-sum(c[j] for j in rest))
        for v in range(lo, min(c[i], left-len(rest)) + 1):
            x[i] = v
            yield from fill(rest, left-v)
        x[i] = 0

    x = [0]*8
    for size in range(1, 4):
        for support in combinations(range(8), size):
            yield from fill(support, r)


def count_rows(t, z):
    """Count the four leading entries by inclusion-exclusion, fixing the last four."""
    tails = (1, 4, 9, 14, 16, 14, 9, 4, 1)
    total = sum(n * (comb(16+2*t+z-j, 3) - comb(max(6-j, 0), 3)
                     - 2*comb(8+t-j, 3) - comb(9+t+z-j, 3))
                for j, n in enumerate(tails))
    if not z:
        assert total == 60*t**3 + 1224*t**2 + 7398*t + 14536
    return total


def growing(base):
    params = [(t, z) for t in range(7) for z in range(7)]
    params += [(12, 0), (0, 25), (50, 13), (10**12, 0), (0, 10**12), (10**12, 10**13)]
    for t, z in params:
        b, d = 7+t+z, 6+t
        c = (b+d-4, b, b, d, 3, 2, 2, 1)
        assert sum(c[:5]) == R+V+5*t+3*z
        lifted = {lift(x, t, z) for x in base}
        assert len(lifted) == 46 and all(passes(c, t, z, x) for x in lifted)
        if max(t, z) <= 50:
            rows = [x for x in sparse(c, b+d) if passes(c, t, z, x)]
            assert len(rows) == 46 and set(rows) == lifted
        if t+z <= 2:
            yes, no = split(c, b+d, 3, 3, b+d, 2*b+d-1)
            assert len(yes)+len(no) == count_rows(t, z)
            assert set(yes) == lifted and all(not passes(c, t, z, x) for x in no)
        assert adversary(lifted, c=c, t=t, z=z) == 247
    print("Growing capacities. All 247 first sets defeated at", len(params), "parameters.")


def main():
    if not __debug__:
        raise RuntimeError("Checks require assertions")
    assert sum(CAP[:5]) == R + V
    passed, failed = split(CAP, R, 3, 3, U, V)
    assert (len(passed), len(passed)+len(failed)) == (46, 14536)
    paths = Counter()
    for label, rows in ((True, passed), (False, failed)):
        for x in rows:
            reads = Reads(x)
            assert sequential(reads) == label, x
            paths[reads.path, label] += 1
    counts = {p: (paths[p, True], paths[p, False]) for p, _ in paths}
    assert counts == {"DAEBC": (4, 2602), "DAEFG": (11, 6254),
                      "DBCFG": (12, 72), "DBCAE": (19, 5562)}
    print("46 of 14536 pass. Five-query paths (pass, fail)", counts, flush=True)
    assert adversary(passed, failed) == 247
    costs, totals, _, conflict = measure(CAP, passed, failed)
    assert costs == (3, 5, 7, 7, 7)
    assert Counter(totals.values()) == {7: 255, 8: 1}
    assert all(bool(conflict[s]) == (s.bit_count() < 7) for s in range(256))
    print("Cmax D B2 F P", costs, "First-set costs", dict(Counter(totals.values())), flush=True)
    data = partitions.tables(CAP, only=R)[R]
    mask = 1 << ((U-1)*sum(CAP[:3]) + V-1)
    for group, label in ((passed, True), (failed, False)):
        assert [tuple(x) for x, bits in data if bool(bits & mask) == label] == group
    assert (R, U, V, 7, 5) in partitions.candidates(CAP, R, data)
    assert [partitions.strategy(CAP, data, U, V, b) for b in (5, 6, 7)] == [
        "gap", "gap", "fixed"]
    assert try_batches(CAP, R, U, V, 6) is None
    assert try_batches(CAP, R, U, V, 7) == ()
    print("Projection, reply partitions and transfers agree. All 247 first sets defeated.")
    growing(passed)


if __name__ == "__main__":
    main()
