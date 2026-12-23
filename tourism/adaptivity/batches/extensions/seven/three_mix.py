# See THREE.md. SPDX-License-Identifier: MIT
"""Finite mixed checks for THREE.md."""


def fail(q, L, x, y):
    return sum(sorted(x)[:4]) > L or sum(sorted(y)[:4]) > 2 * q - L


def ask(q, L, g, b, k, c, j, h):
    a = q - g - b
    for z in range(max(0, L - q + g), L + 1) if k == 2 else (min(L, (L + g) // 2),):
        for u in range((min(a, q - g - L + z) if k == 0 else 0) + 1):
            for v in range((min(b, L - z) if k == 1 else 0) + 1):
                for f in range(j + 1):
                    for e in range(h + 1):
                        d = z - L + a + f + e - u + v
                        if 0 <= d <= c and fail(
                            q,
                            L,
                            [c - d, f, e, z, q - u, q, v],
                            [d, j - f, h - e, q + g - z, u, 0, q - v],
                        ):
                            return True
    return False


def hid(q, L, g, b, k, c, j):
    a = q - g - b
    for u in range((a if k == 0 else 0) + 1):
        for v in range((min(L, b) if k == 1 else 0) + 1):
            for f in range(j + 1):
                for i in range(c + 1):
                    z = L + c - a + u - v - f - i
                    if 0 <= z <= q + g and fail(
                        q, L, [i, f, z, q - u, q, v, 0], [c - i, j - f, q + g - z, u, 0, q - v, q]
                    ):
                        return True
    return False


def double_x(q, b, k, x, h, j, r):
    a = q - b
    for z in range(4) if k == 2 else (1,):
        for u in range((min(a, q - 3 + z) if k == 0 else 0) + 1):
            for v in range((min(b, 3 - z) if k == 1 else 0) + 1):
                for d in range(x + 1):
                    for e in range(h + 1):
                        f = 3 - a + d + e - z + u - v
                        if 0 <= f <= j and fail(
                            q,
                            3,
                            [x - d, h - e, z, f, r - u, v, 0],
                            [d, e, q - z, j - f, u, q - v, q],
                        ):
                            return True
    return False


def run():
    cnt = [0, 0, 0, 0]
    for q in (4, 5, 6):
        for b in range(q + 1):
            for k in range(3):
                cnt[0] += 1
                if double_x(q, b, k, q, q, q, q):
                    continue
                assert (q, b, k) == (4, 1, 0)
                assert double_x(q, b, k, q + 1, q, q, q)
                assert double_x(q, b, k, q, q, q + 1, q)
                assert double_x(q, b, k, q, q, q, q + 1)
                cnt[3] += 3
    q = 4
    for b in range(3):
        for k in range(3):
            cnt[1] += 1
            if ask(q, 3, 0, b, k, q, q, q):
                continue
            assert (b, k) == (2, 2)
            assert ask(q, 3, 0, b, k, q + 1, q, q)
            assert ask(q, 3, 0, b, k, q, q + 1, q)
            cnt[3] += 2
    for g in range(2):
        for b in range(1, 3 - g):
            for k in range(2):
                cnt[2] += 1
                if hid(q, 3, g, b, k, q, q):
                    continue
                assert (g, b, k) == (0, 2, 1)
                assert hid(q, 3, g, b, k, q + 1, q)
                assert hid(q, 3, g, b, k, q, q + 1)
                cnt[3] += 2
    print("XX, YY, hidden, larger", cnt)
    print("exceptions 0")


if __name__ == "__main__":
    run()
