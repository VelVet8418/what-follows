# See BALANCED.md. SPDX-License-Identifier: MIT
"""Finite mixed-leaf transfer check for BALANCED.md."""

from itertools import product
from collections import Counter


def fails(q, g, a, x, y):
    return sum(sorted(x)[-3:]) < sum(x) - q or sum(sorted(y)[-3:]) < sum(y) - q


def asked(q, g, a, t, k, c, h, j):
    # X,X,Y hidden. k=0 is last X, k=1 last Y, k=2 marker.
    b = q - g - a
    for z in range(g, q + 1) if k == 2 else (t,):
        for u in range((min(a, z - g) if k == 0 else 0) + 1):
            for v in range((min(b, q - z) if k == 1 else 0) + 1):
                for d in range(c + 1):
                    for e in range(h + 1):
                        f = q - a + d + e - z + u - v
                        if not 0 <= f <= j:
                            continue
                        if fails(
                            q,
                            g,
                            a,
                            [c - d, h - e, z, f, q - u, v, 0],
                            [d, e, q + g - z, j - f, u, q - v, q],
                        ):
                            return True
    return False


def hidden(q, g, a, c, j):
    # X,Y,m hidden. Last question in X.
    for u in range(a + 1):
        for i in range(c + 1):
            for l in range(j + 1):
                z = c + q - a + u - i - l
                if not 0 <= z <= q + g:
                    continue
                if fails(
                    q, g, a, [q, q - u, 0, 0, i, l, z], [0, u, q, q, c - i, j - l, q + g - z]
                ):
                    return True
    return False


def run():
    cnt = Counter()
    for q in range(4, 21):
        for g in range(q + 1):
            for a in range(q - g + 1):
                for t in {(q + g) // 2, (q + g + 1) // 2}:
                    for k in range(3):
                        cnt["asked"] += 1
                        if asked(q, g, a, t, k, q, q, q):
                            continue
                        assert g == 0 and q in (4, 5)
                        for c, h, j in ((q + 1, q, q), (q, q, q + 1)):
                            assert asked(q, g, a, t, k, c, h, j)
                            cnt["asked larger"] += 1
                cnt["hidden"] += 1
                if hidden(q, g, a, q, q):
                    continue
                assert g == 0 and q == 4
                for c, j in ((q + 1, q), (q, q + 1)):
                    assert hidden(q, g, a, c, j)
                    cnt["hidden larger"] += 1
    print(dict(cnt))
    print("exceptions 0")


if __name__ == "__main__":
    run()
