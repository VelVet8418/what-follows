"""Small finite checks of RANK_THREE.md, Python 3.10+, standard library only.

python -B check_rank_three.py 7 5 6
python -B check_rank_three.py 8 4 6
python -B check_rank_three.py 8 4 7
python -B check_rank_three.py examples

The search uses the threshold-bitset idea of the project's
tourism/adaptivity/batches/check_structural.py. After selection, this script
enumerates the actual rows for each retained parameter setting. The proof
does not rely on the tests.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
import sys


def tight(c, p, loss=3, report_depth=False):
    """Yield (R,U,V) with prefix p and adaptive depth <= p-loss.

    Bit u*a+v is the label for strict caps u,v, using a=sum(top three c).
    A negative cap has the effect of zero since both row totals are positive.
    Caps >= a give a constant decision. Exchanging rows permits R<=sum(c)/2.
    """
    a = sum(c[:3])
    full = (1 << (a * a)) - 1
    rectangles = [[((1 << (i*a)) - 1) // ((1 << a) - 1) * ((1 << j) - 1)
                   for j in range(a + 1)] for i in range(a + 1)]

    def children(cs, r, X, Y, j):
        w, rest = cs[j], cs[:j] + cs[j+1:]
        for x in range(max(0, r - sum(rest)), min(w, r) + 1):
            y = w - x
            xx = X if x <= X[2] else tuple(sorted(X[:2] + (x,), reverse=True))
            yy = Y if y <= Y[2] else tuple(sorted(Y[:2] + (y,), reverse=True))
            yield rest, r - x, xx, yy

    @lru_cache(maxsize=100_000)
    def extrema(cs, r, X, Y):
        if len(cs) == 1:
            b = rectangles[sum(X)+max(0, r-X[2])][sum(Y)+max(0, cs[0]-r-Y[2])]
            return b, b
        low, high = full, 0
        for state in children(cs, r, X, Y, 0):
            z, w = extrema(*state)
            low &= z
            high |= w
        return low, high

    @lru_cache(maxsize=100_000)
    def insufficient(cs, r, X, Y, k):
        if k == 0:
            lo, hi = extrema(cs, r, X, Y)
            return hi ^ lo
        bits = 0
        for state in children(cs, r, X, Y, 0):
            bits |= insufficient(*state, k-1)
        return bits

    @lru_cache(maxsize=100_000)
    def tree(cs, r, X, Y, budget):
        if budget == 0:
            lo, hi = extrema(cs, r, X, Y)
            return full ^ (hi ^ lo)
        solved = 0
        for j, w in enumerate(cs):
            if j and cs[j-1] == w:
                continue
            good = full
            for state in children(cs, r, X, Y, j):
                good &= tree(*state, budget-1)
            solved |= good
            if solved == full:
                break
        return solved

    for R in range(1, sum(c)//2 + 1):
        root = c, R, (0, 0, 0), (0, 0, 0)
        bits = insufficient(*root, p-1)
        if p < len(c)-1:
            bits &= ~insufficient(*root, p)
        if bits:
            bits &= tree(*root, p-loss)
        if bits and loss == 3:
            assert not bits & tree(*root, p-4)
        low = bits & tree(*root, p-3) if bits and report_depth else 0
        if low:
            assert not low & tree(*root, p-4)
        while bits:
            bit = bits & -bits
            u, v = divmod(bit.bit_length()-1, a)
            bits &= bits-1
            if report_depth:
                assert loss == 2
                yield R, u+1, v+1, p-3 if bit & low else p-2
            else:
                yield R, u+1, v+1
    for f in tree, insufficient, extrema:
        f.cache_clear()


def rows(c, R):
    def extend(k, r, room, x):
        if k == len(c):
            assert r == 0
            yield x
            return
        room -= c[k]
        for v in range(max(0, r-room), min(r, c[k])+1):
            yield from extend(k+1, r-v, room, x+(v,))
    yield from extend(0, R, sum(c), ())


def check(c, R, U, V, p):
    """Count configurations, boundary transfers, and valid omission choices."""
    E, P, L = tuple(range(p-1)), p-1, tuple(range(p, len(c)))
    g = p-6
    counts = Counter(settings=1)
    triples = {}
    at_star = set()
    for rev in (False, True):
        total, u, v = (sum(c)-R, V, U) if rev else (R, U, V)
        J = total-u
        t_star = min(c[P]-1, (u-1)//3)
        if t_star >= 1:
            h_star = sum(min(c[l], t_star) for l in L)
            for W in combinations(range(5), 3):
                K = sum(c[i] for i in W)-v
                if sum(c[i] for i in range(5) if i not in W) < u-t_star-1:
                    continue
                if K >= 0 and 0 <= J <= g*t_star+h_star-1+min(K, 3*t_star):
                    at_star.add((rev, W))
        for t in range(1, c[P]):
            H = sum(min(c[l], t) for l in L)
            r = max(0, J-g*t-H+1)
            for a, b in combinations(E, 2):
                q = u-t-1
                ways = min(c[a], q-t) - max(t, q-c[b]) + 1
                if ways <= 0:
                    continue
                for W in combinations([i for i in E if i not in (a, b)], 3):
                    K = sum(c[i] for i in W)-v
                    if K < 0 or not 0 <= J <= g*t+H-1+min(K, 3*t):
                        continue
                    counts["configurations"] += ways
                    assert 0 <= J <= K <= t
                    assert all(c[i] <= t for i in L)
                    assert max(W) < 5 and triples.setdefault(rev, W) == W
                    assert all(c[i] > c[P]+K-r for i in W)
    assert triples and set(triples.items()) == at_star

    def complement(x):
        return tuple(k-v for k, v in zip(c, x))

    def peak(x):
        return sum(sorted(x)[-3:])

    flags = {x: (peak(x) >= U, peak(complement(x)) >= V) for x in rows(c, R)}
    yes = {x: a and b for x, (a, b) in flags.items()}
    counts["tables"] = len(yes)
    critical = set()
    orientations = set()
    for z, label in yes.items():
        if label:
            continue
        for l in L:
            for step in (-1, 1):
                w = list(z)
                w[P] += step
                w[l] -= step
                if not yes.get(tuple(w), False):
                    continue
                rev = step == -1
                assert flags[z] == (rev, not rev)
                W = triples[rev]
                x = complement(z) if rev else z
                total, u, v = (sum(c)-R, V, U) if rev else (R, U, V)
                K, J = sum(c[i] for i in W)-v, total-u
                assert sum(x[i] for i in W) <= K
                companions = 0
                for a, b in combinations([i for i in range(len(c)) if i not in (P, l)], 2):
                    if x[a]+x[b]+x[P] != u-1:
                        continue
                    companions += 1
                    s = min(x[a], x[b], x[P])
                    assert 0 <= J <= K <= s and all(c[i] <= s for i in L)
                    d = sum(i in W or i in L for i in (a, b))
                    if d:
                        assert (d, s, J, K) == (1, 1, 0, 1)
                        counts["external_companion_choices"] += 1
                assert companions
                critical.add(z)
                orientations.add(rev)
                counts["boundary_transfers"] += 1
    assert critical and orientations == set(triples)
    choices = set.intersection(*(set(W) for W in triples.values()))
    assert choices
    for b in sorted(choices):
        def first(x):
            return tuple(x[i] for i in E if i != b)

        hard = {first(x) for x in critical}
        labels = {}
        for x, label in yes.items():
            key = first(x)
            answer = x[P] if key in hard else x[b]
            assert labels.setdefault((key, answer), label) == label
        counts["omission_choices"] += 1
    return counts


def run(vectors, p):
    counts = Counter()
    for c in vectors:
        counts["capacity_vectors"] += 1
        for R, U, V in tight(c, p):
            try:
                counts.update(check(c, R, U, V, p))
            except AssertionError:
                print("Check failed", c, R, U, V, p)
                raise
    print(p, dict(counts))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Checks require assertions")
    if sys.argv[1:] == ["examples"]:
        # Two nonuniform settings and members of the project's sharp family.
        run([(5, 5, 4, 3, 2, 2, 1), (5, 5, 3, 3, 3, 2, 1),
             (11, 11, 6, 5, 4, 2, 1)], 6)
        run([(6, 4, 4, 4, 3, 3, 3, 1), (6, 4, 4, 4, 3, 3, 3, 1, 1, 1)], 7)
    else:
        n, upper, p = map(int, sys.argv[1:])
        if not (n > p >= 6 and upper >= 1):
            raise ValueError("Require n > p >= 6 and positive maximum capacity")
        run(combinations_with_replacement(range(upper, 0, -1), n), p)
