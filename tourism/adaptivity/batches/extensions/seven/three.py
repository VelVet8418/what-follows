# See THREE_SHORT.md. SPDX-License-Identifier: MIT
from itertools import product
from collections import Counter


def solve(L, q, D, where, g, beta, R, role, t0, bonus=(0, 0, 0, 0)):
    p = q + D
    c = [p] * 7
    c[where] = q
    if where != 6:
        c[6] += g
    w = p + q - c[6] - R
    if w < beta:
        return True
    alpha = w - beta
    for i, k in enumerate([2, 4, 5]):
        c[k] += bonus[i]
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


from itertools import product


def hidden(L, q, D, where, g, beta, R, bonus=(0, 0, 0, 0)):
    p = q + D
    c = [p] * 7
    c[where] = q
    if where != 6:
        c[6] += g
    w = p + q - c[6] - R
    if w < beta:
        return True
    alpha = w - beta
    for i, k in enumerate([2, 4, 5, 6]):
        c[k] += bonus[i]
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
        args = 3, 4, delta, h, g, beta, R
        exceptional = (
            delta == 1
            and g == R == 0
            and ((h in (2, 6) and beta == 2) or (h in (4, 5) and beta == 1))
        )
        for role in "mXY":
            cnt["asked"] += 1
            if solve(*args, role, 1 if h == 6 else 2):
                continue
            assert exceptional and role == "m", (args, role)
            cnt["marker fourth"] += 1
            for i, j in enumerate((2, 4, 5)):
                if j == h:
                    continue
                assert solve(*args, role, 1, tuple(int(k == i) for k in range(3)))
                cnt["increases"] += 1
        cnt["hidden"] += 1
        if hidden(*args):
            continue
        if h == 5 and beta == 0:
            cnt["replacement"] += 1
            continue
        assert exceptional, args
        cnt["Y fourth"] += 1
        for i, j in enumerate((2, 4, 5)):
            if j == h:
                continue
            if h == 5 and j == 4:
                continue
            assert hidden(*args, tuple(int(k == i) for k in range(4)))
            cnt["increases"] += 1
    print(dict(cnt))
    print("exceptions 0")


if __name__ == "__main__":
    run()
