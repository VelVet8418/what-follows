"""Small exhaustive checks for the general-rank appendix of FIXED.md.

Standalone, Python 3.10+. No portfolio data or other project code is used.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import ceil, floor


def level(caps, need):
    """First real z >= 0 where sum(min(cap,z)) reaches min(need,sum(caps))."""
    caps = sorted(caps)
    if not caps or need <= 0:
        return Fraction(0)
    for i, cap in enumerate(caps):
        n = len(caps) - i
        if need <= n * cap:
            return Fraction(need, n)
        need -= cap
    return Fraction(caps[-1])


def optimum(c, R, u, i, j, h, k):
    """Largest complementary top-k after a top-h crossing, or -1 if impossible."""
    D = R - u
    best = -1
    if D <= 0:
        return best
    rest = set(range(len(c))) - {i, j}
    for partners in combinations(rest, h-1):
        X = set(partners) | {i}
        O = set(range(len(c))) - X
        b = sorted((c[t] - int(t == i) for t in X), reverse=True)
        outside = [c[t] for t in O]
        M = sum(b) - u
        if M < 0 or sum(outside) < D:
            continue
        L = ceil(level(outside, D))
        H = min(min(b), u // h)
        if L > H:
            continue

        for q in range(min(h, k) + 1):
            P = sum(b[:q])
            for e in (0, 1):
                n = k - q - e
                if not 0 <= n <= len(O)-1:
                    continue
                chosen = sorted(O - {j}, key=c.__getitem__, reverse=True)[:n]
                W = set(chosen) | ({j} if e else set())
                K = D - e
                a = sorted((c[t] for t in O-W), reverse=True)
                if q == 0:
                    z = H
                else:
                    r = a[q-1] if len(a) >= q else 0
                    d = min(r, level(a, K))
                    z = min(H, max(L, d, Fraction(P-M, q)))

                def value(s):
                    inside = min(M, P - q*s)
                    loss = max(0, K - sum(min(t, s) for t in a))
                    return inside + sum(c[t] for t in W) - loss

                candidate = max(value(floor(z)), value(ceil(z)))
                # Extra check feasible here only because test capacities are small.
                assert candidate == max(value(s) for s in range(L, H+1))
                best = max(best, candidate)
    return best


def direct(c):
    """Reference calculation from all actual rows and all feasible unit transfers."""
    m = len(c)
    best = defaultdict(lambda: -1)
    for x in product(*(range(cap+1) for cap in c)):
        for i, j in product(range(m), repeat=2):
            if i == j or x[i] == c[i] or x[j] == 0:
                continue
            z = list(x)
            z[i] += 1
            z[j] -= 1
            y = sorted([cap-t for cap, t in zip(c, z)], reverse=True)
            for h in range(2, m):
                u = sum(sorted(x, reverse=True)[:h])
                if sum(sorted(z, reverse=True)[:h]) <= u:
                    continue
                for k in range(2, m):
                    key = sum(x), u, i, j, h, k
                    best[key] = max(best[key], sum(y[:k]))
    return best


def check():
    count = 0
    for m in range(3, 6):
        for c in combinations_with_replacement(range(1, 4), m):
            if sum(c) > 10:
                continue
            best = direct(c)
            for i, j in product(range(m), repeat=2):
                if i == j:
                    continue
                for h, k in product(range(2, m), repeat=2):
                    for R in range(1, sum(c)):
                        for u in range(h, R):
                            key = R, u, i, j, h, k
                            assert best[key] == optimum(c, *key), (c, key)
                            count += 1
    print('Directed general-rank comparisons', count)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    check()
