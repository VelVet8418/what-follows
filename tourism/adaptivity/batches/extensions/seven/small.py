# See SMALL.md. SPDX-License-Identifier: MIT
"""Arithmetic checks for the small overlap boundary. See SMALL.md."""

from itertools import product

count = 0
for q, L, K in [(3, 3, 4), (3, 3, 5), (3, 4, 4), (3, 4, 5), (3, 5, 5), (4, 4, 5)]:
    p = L + K - q
    for alpha in range(p + 1):
        beta = p - alpha
        for r, s in product(range(q + 1), repeat=2):
            v0 = q // 2
            special = r + s == 1 and alpha == K - q + v0 and min(L - v0, alpha) == 2
            if not special:
                if r and alpha - r < 2 * p - 2 * q - 1:
                    continue
                if s and beta - s < 2 * p - 2 * q - 1:
                    continue
            assert r <= alpha and s <= beta

            if r:
                assert max(q, p - r) >= beta + 1 and alpha - r >= 1
            if s:
                assert max(q, p - s) >= alpha + 1 and beta - s >= 1
            if r + s >= 2:
                v = next(
                    v
                    for v in range(q + 1)
                    if q - K + r <= v <= L - s and 2 * q - K - s <= 2 * v <= L + r - 1
                )
            else:
                v = v0 - int(r + s == 1 and q == 4 and s == 1)
            a, b = L - v - s, K - q + v - r
            aa, bb = alpha - r, beta - s
            assert min(a, b) >= 0
            if r + s:
                assert 2 * q - K - s <= 2 * v <= L + r - 1
            else:
                assert a >= v and b >= q - v and min(a, b) >= 2
            d, f = max(0, aa - a), max(0, a - aa)
            t = min(aa - d, bb - f) + 1
            D, F = d + t, f + t
            e = max(0, D + F - p)
            if e == 1:
                assert min(D, F) >= 2
            if e == 2:
                assert r + s == 0 and alpha == b and (D, F) == (b + 1, a + 1)
            count += 1
assert count == 93
print({"charge and margin cases": count})
print("exceptions 0")
