# See ASYMMETRIC.md. SPDX-License-Identifier: MIT
"""Finite mixed checks for ASYMMETRIC.md."""


def fail(q, L, x, y):
    return sum(sorted(x)[:4]) > L or sum(sorted(y)[:4]) > 2 * q - L


def ask(q, L, g, b, k, c, j, h):
    a = q - g - b
    for z in range(max(0, L - q + g), L + 1) if k == 2 else (min(L, (L + g + 1) // 2),):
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


def run():
    count = [0, 0, 0]
    for L in range(4, 11):
        q = L + 1
        for g in range(L + 1):
            t = (L + g + 1) // 2
            v = t - g
            for b in range(v + 1):
                if b + 1 <= 2 * min(v, L - t + g - 1):
                    continue
                for k in range(3):
                    count[0] += 1
                    if ask(q, L, g, b, k, q, q, q):
                        continue
                    assert (L, g, b, k) in {(4, 0, 2, 2), (5, 0, 3, 1)}
                    assert ask(q, L, g, b, k, q + 1, q, q)
                    assert ask(q, L, g, b, k, q, q + 1, q)
                    count[2] += 2
        for g in range(3):
            for b in range(q - g + 1):
                if 2 * b <= L - 3 or 2 * (b + g) >= L + 3:
                    continue
                for k in range(2):
                    count[1] += 1
                    if hid(q, L, g, b, k, q, q):
                        continue
                    assert (L, g, b, k) == (4, 0, 2, 1)
                    assert hid(q, L, g, b, k, q + 1, q)
                    assert hid(q, L, g, b, k, q, q + 1)
                    count[2] += 2
    print("asked, hidden, larger", count)
    print("exceptions 0")


if __name__ == "__main__":
    run()
