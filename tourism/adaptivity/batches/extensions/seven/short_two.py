# See SHORT_TWO.md. SPDX-License-Identifier: MIT
from itertools import product
from collections import Counter
from majority import S, ideals, probes


def solve(L, q, D, where, g, beta, R, role, t0):
    p = q + D
    c = [p] * 7
    c[where] = q
    if where != 6:
        c[6] += g
    w = p + q - c[6] - R
    if w < beta:
        return True
    alpha = w - beta
    U = sum(c[:3]) - alpha - R
    V = sum(c[3:6]) - beta
    for t in range(max(0, L - w), L + 1) if role == "m" else [max(t0, L - w)]:
        a = L - t
        for z in range(min(beta, a) + 1) if role == "Y" else [0]:
            for u in range(min(alpha, w - a) + 1) if role == "X" else [0]:
                total = c[2] - alpha + a + u - z
                for v in range(min(total, c[2]) + 1):
                    for f in range(min(total - v, c[4]) + 1):
                        x = [c[0] - R, c[1] - u, v, z, f, total - v - f, t]
                        y = [b - i for i, b in zip(x, c)]
                        if min(x + y) < 0:
                            continue
                        if sum(sorted(x)[-3:]) < U or sum(sorted(y)[-3:]) < V:
                            return (t, z, u, v, f, total - v - f)
    return False


def hidden(L, q, D, where, g, beta, R):
    p = q + D
    c = [p] * 7
    c[where] = q
    if where != 6:
        c[6] += g
    w = p + q - c[6] - R
    if w < beta:
        return True
    alpha = w - beta
    U = sum(c[:3]) - alpha - R
    V = sum(c[3:6]) - beta
    for z in range(min(L, beta) + 1):
        total = c[2] - alpha + L - z
        for v in range(min(total, c[2]) + 1):
            for f in range(min(total - v, c[5]) + 1):
                x = [c[0] - R, c[1], v, 0, z, f, total - v - f]
                y = [b - i for i, b in zip(x, c)]
                if min(x + y) < 0:
                    continue
                if sum(sorted(x)[-3:]) < U or sum(sorted(y)[-3:]) < V:
                    return (z, v, f, total - v - f)
    return False


def run():
    cnt = Counter()
    for delta, h, g, beta, R in product((1, 2), range(7), range(3), range(3), range(3)):
        if h == 6 and g:
            continue
        u = beta + R + g + (0 if h in (2, 6) else delta)
        if u > 2:
            continue
        args = 2, 3, delta, h, g, beta, R
        for role in "mXY":
            cnt["asked"] += 1
            assert solve(*args, role, 0 if h == 6 else 1), (args, role)
        cnt["hidden"] += 1
        if hidden(*args):
            continue
        assert beta == 0 and h in (3, 4, 5)
        if delta == 1:
            assert h == 5
            cnt["replacement"] += 1
        else:
            assert g == R == 0 and u == 2
            cnt["uniform"] += 1
    cnt.update(interior())
    print(dict(cnt))
    print("exceptions 0")


def interior():
    t = frozenset({3, 4, 5})
    order = ideals()
    n = cases = 0
    for f in {u - v for u in order for v in order if v < u}:
        if any((x - {i}) | {j} not in f for x in f for i in x & t for j in t - x):
            continue
        for l in {f - u for u in order}:
            if any((x - {i}) | {j} not in l for x in l for i in x & t for j in t - x):
                continue
            if not probes(f, l, frozenset()):
                continue
            n += 1
            for k in S - t:
                a = S - t - {k}
                b = {a | {j} for j in t}
                if b <= l:
                    cases += 1
                    assert b == l == f
    return {"suffix patterns": n, "interior": cases}


if __name__ == "__main__":
    run()
