"""Small independent finite checks of the structural claims in BATCH_PROOF.md.

Usage: python -B check_structural.py 6 5 5
Arguments are number of columns, largest allowed column sum, prefix length P.
The script uses only the Python standard library. The proof needs no computation.
"""
from functools import cache
from itertools import combinations, combinations_with_replacement
import sys


def rows(c, r):
    def visit(k, rem, avail, prefix):
        if k == len(c):
            assert rem == 0
            yield prefix
            return
        avail -= c[k]
        for a in range(max(0, rem-avail), min(c[k], rem)+1):
            yield from visit(k+1, rem-a, avail, prefix+(a,))
    return visit(0, r, sum(c), ())


def peak(x):
    return sum(sorted(x)[-2:])


def structural(c, r, U, V, P):
    E = tuple(range(P-1))
    p = P-1
    L = tuple(range(P, len(c)))
    Gsize = P-4
    # Enumerate every normal configuration by its exact feasibility criterion.
    configs = []
    for reverse in (False, True):
        R, a, b = (sum(c)-r, V, U) if reverse else (r, U, V)
        J = R-a
        for t in range(1, c[p]):
            alpha = a-t-1
            if alpha < t:
                continue
            H = sum(min(c[l], t) for l in L)
            for A in E:
                if c[A] < alpha:
                    continue
                rest = tuple(h for h in E if h != A)
                for B, C in combinations(rest, 2):
                    K = c[B]+c[C]-b
                    if K < 0 or not 0 <= J <= Gsize*t + H-1 + min(K, 2*t):
                        continue
                    assert J <= K <= t
                    assert max(c[l] for l in L) <= t
                    assert [(i, j) for i, j in combinations(rest, 2)
                            if c[i]+c[j] >= b] == [(B, C)]
                    configs.append((reverse, A, t, (B, C)))
    kinds = {(rev, W) for rev, A, t, W in configs}
    assert len(kinds) == 1, configs
    reverse, W = next(iter(kinds))
    if reverse:
        r, U, V = sum(c)-r, V, U
    flags = {}
    for x in rows(c, r):
        y = tuple(v-a for v, a in zip(c, x))
        flags[x] = peak(x) >= U, peak(y) >= V
    verdict = {x: a and b for x, (a, b) in flags.items()}
    critical = []
    for z in flags:
        if verdict[z]:
            continue
        for l in L:
            for d in (1, -1):
                x = list(z)
                x[p] += d
                x[l] -= d
                w = tuple(x)
                if not verdict.get(w, False):
                    continue
                assert d == 1 and flags[z] == (False, True)
                assert sum(c[h]-z[h] for h in W) >= V
                t = z[p]
                alpha = U-t-1
                assert any(z[A] == alpha for A in E+L if A != l)
                assert max(c[h] for h in L) <= min(t, alpha)
                critical.append((z, t+1))
    assert critical
    # Once any one member B of W has been omitted, the final question is p
    # on a branch with a p-to-tail flip, and B on every other branch.
    for B in W:
        first = tuple(h for h in E if h != B)

        def key(x):
            return tuple(x[h] for h in first)

        hard = {}
        for z, threshold in critical:
            assert hard.setdefault(key(z), threshold) == threshold
        known = {}
        for x in flags:
            a = key(x)
            if a in hard:
                assert verdict[x] == (x[p] >= hard[a])
            else:
                q = a, x[B]
                assert known.setdefault(q, verdict[x]) == verdict[x]
    return len(configs), len(critical)


def labels(c, P):
    # All cap pairs at once. Bit u*T+v records the label for strict caps u,v.
    # Because both row totals are positive, a negative cap has the effect of
    # zero. Caps >= T give constant failure. The row order is interchangeable.
    T = sum(c[:2])
    full = (1 << (T*T))-1
    masks = [[((1 << b)-1)*(((1 << (T*a))-1)//((1 << T)-1))
              for b in range(T+1)] for a in range(T+1)]

    def children(rest, r, x, X, y, Y, j):
        w = rest[j]
        short = rest[:j]+rest[j+1:]
        for a in range(max(0, r-sum(short)), min(w, r)+1):
            b = w-a
            yield (short, r-a, max(x, a), max(X, min(x, a)),
                   max(y, b), max(Y, min(y, b)))

    @cache
    def extrema(rest, r, x, X, y, Y):
        if len(rest) == 1:
            h = masks[x+max(X, r)][y+max(Y, rest[0]-r)]
            return h, h
        all_yes, any_yes = full, 0
        for ch in children(rest, r, x, X, y, Y, len(rest)-1):
            a, b = extrema(*ch)
            all_yes &= a
            any_yes |= b
        return all_yes, any_yes

    @cache
    def adaptive(rest, r, x, X, y, Y, budget):
        # Labels solvable within this remaining allowance.
        if budget == 0:
            a, b = extrema(rest, r, x, X, y, Y)
            return full ^ (a ^ b)
        ans = 0
        for j, w in enumerate(rest):
            if j and w == rest[j-1]:
                continue
            good = full
            for ch in children(rest, r, x, X, y, Y, j):
                good &= adaptive(*ch, budget-1)
            ans |= good
        return ans

    @cache
    def insufficient(rest, r, x, X, y, Y, count):
        if count == 0:
            a, b = extrema(rest, r, x, X, y, Y)
            return a ^ b
        ans = 0
        for ch in children(rest, r, x, X, y, Y, 0):
            ans |= insufficient(*ch, count-1)
        return ans

    for r in range(1, sum(c)//2+1):
        s = c, r, 0, 0, 0, 0
        bits = adaptive(*s, P-2) & insufficient(*s, P-1) & ~insufficient(*s, P)
        if bits:
            assert not bits & adaptive(*s, P-3), (c, r, P)
        while bits:
            u, v = divmod((bits & -bits).bit_length()-1, T)
            bits &= bits-1
            yield r, u+1, v+1
    extrema.cache_clear()
    adaptive.cache_clear()
    insufficient.cache_clear()


def run(n, upper, P):
    if not (n > P >= 5 and upper >= 1):
        raise ValueError("Require n > P >= 5 and upper >= 1")
    if not __debug__:
        raise RuntimeError("Run without -O so that the checks execute")
    counts = dict(capacity_vectors=0, instances=0, configurations=0, flips=0)
    for c in combinations_with_replacement(range(upper, 0, -1), n):
        counts["capacity_vectors"] += 1
        for r, U, V in labels(c, P):
            counts["instances"] += 1
            try:
                configs, flips = structural(c, r, U, V, P)
            except AssertionError:
                print("Countercheck", c, r, U, V, P, flush=True)
                raise
            counts["configurations"] += configs
            counts["flips"] += flips
    print(counts)


if __name__ == "__main__":
    run(*map(int, sys.argv[1:]))
