# See CHARGE.md. SPDX-License-Identifier: MIT
"""Supplementary baseline regression for the mixed leaves of SHORT.md."""

from collections import Counter


def split(n):
    return [n // 2, n - n // 2]


def dist(n, lo, hi):
    assert sum(lo) <= n <= sum(hi) and all(i <= j for i, j in zip(lo, hi)), (n, lo, hi)
    x = lo[:]
    for i in range(len(x)):
        x[i] += min(hi[i] - x[i], n - sum(x))
    return x


def run(L, q, p, where, g, alpha, cnt, R, before):
    c = [p] * 7
    c[where] = q
    if where != 6:
        c[6] += g
    w = p + q - c[6]
    beta = w - alpha
    U = sum(c[:3]) - alpha
    V = sum(c[3:6]) - beta
    if R > c[0] - L - 1:
        if where == 0:
            return
        c[0] = L + 1 + R
        U = sum(c[:3]) - alpha
    if R and R > 2 * L + 3 - p:
        return
    w -= R
    alpha -= R

    def check(x, good, kind):
        x[0] -= R
        y = [a - b for a, b in zip(c, x)]
        assert min(x + y) >= 0 and sum(x) == U + L, (c, x, y, U, L, kind)
        assert (sum(sorted(x)[-3:]) >= U and sum(sorted(y)[-3:]) >= V) == good, (
            kind,
            L,
            q,
            p,
            where,
            g,
            alpha,
            c,
            x,
            y,
            U,
            V,
        )
        cnt[kind] += 1

    t = max((L - int(where == 6)) // 2, L - w)
    a = L - t
    d = max(0, alpha - a)
    f = max(0, a - alpha)
    check([c[0], c[1], c[2] - d, 0, 0, f, t], True, "pass")
    need = max(t, a + 1)
    if alpha + 1 <= sum(c[1:3]) - 2 * need:
        u1, u2 = dist(alpha + 1, [0, 0], [c[1] - need, c[2] - need])
        check([c[0], c[1] - u1, c[2] - u2, 0, 0, a + 1, t], False, "XX")
    r = q if where < 3 else p
    D = r - w
    if r - alpha >= max(t, (a + 2) // 2) + 1:
        d, f = alpha + 1, a + 1
    elif where != 6 and D == t:
        d, f = w - a + 2, 2
    else:
        d, f = w - a + 1, beta + 1
    check([c[0], c[1], c[2] - d, 0] + split(f) + [t], False, "YY")
    r, b = c[2], c[5]
    D = r - w
    u = r - alpha

    def hidden(z, v, good):
        check([c[0], c[1], v[0], 0, z, v[1], v[2]], good, "mixed")

    if 2 * u >= L + 3:
        hidden(0, [u - 1] + split(L + 1), False)
        hidden(0, [u, 0, L], True)
    elif 2 * u + min(beta, u - 1) >= L + 3:
        z = min(beta, u - 1)
        hidden(z, [u - 1] + split(L + 1 - z), False)
        hidden(z, [u, 0, L - z], True)
    elif b == p or p - q + 3 <= L:
        cap = [r, b, c[6]]
        H = (p if 3 <= where < 5 else q) - L + beta + 1
        y = dist(p + q + b - L - R, [max(0, H - R)] * 3, [min(i, b - 1) for i in cap])
        hidden(beta, [i - j for i, j in zip(cap, y)], False)
        hidden(beta, [u, 0, L - beta], True)
    else:
        assert beta == 0
        hidden(beta + 1, [L - 1, 0, D], False)
        hidden(beta + 1, [D + L - 1, 0, 0], True)


if __name__ == "__main__":
    cnt = Counter()
    for L in range(4, 13):
        for q in (L + 1, L + 2, L + 4):
            for p in (q + 1, q + 2, q + L // 2):
                for where in range(7):
                    for g in range(q + 1) if where != 6 else [0]:
                        w = p if where == 6 else q - g
                        for alpha in range(w + 1):
                            for R in range(min(alpha, 2 * L + 3 - p) + 1):
                                run(L, q, p, where, g, alpha, cnt, R, False)
    print(dict(cnt))
