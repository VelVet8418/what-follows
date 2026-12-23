"""Regression check of the pair tables against original, independent top-three predicates."""

# SPDX-License-Identifier: MIT
import random
import one, two
from collections import Counter
from functools import lru_cache
from itertools import combinations

rng = random.Random(1746353)
T = frozenset(range(7))


@lru_cache(maxsize=64)
def lookup(L, X, m, M, s, markers):
    tab = {}
    for row, pairs in (one if L == 1 else two).casesx(X, m, M, s, L, markers):
        tab[row] = tab.get(row, (1 << 21) - 1) & pairs
    return tab


def check(x, c, L, K, flags, cnt):
    def passes():
        return sum(sorted(x)[:4]) <= L and sum(sorted(b - a for a, b in zip(x, c))[:4]) <= K

    assert passes()
    cnt["rows"] += 1
    for k, (i, j) in enumerate(combinations(range(7), 2)):
        if not flags >> k & 1:
            continue
        for i0, j0 in [(i, j), (j, i)]:
            if x[i0] and x[j0] < c[j0]:
                x[i0] -= 1
                x[j0] += 1
                assert passes(), (x, c, L, K, i0, j0)
                x[i0] += 1
                x[j0] -= 1
                cnt["moves"] += 1


def run(L):
    cnt = Counter()
    for _ in range(2600):
        q = rng.randrange(2 * L + 2, 23)
        K = 2 * q - L
        c = sorted(
            [q + rng.choice([0, 0, 1, 2, 3, q, 2 * q]) for _ in range(5)] + [q, q], reverse=True
        )
        M = frozenset(i for i in T if c[i] == q)
        X = frozenset(rng.sample(range(7), 3))
        J = T - X
        s = rng.choice([0, 1, 2, 3, rng.randrange(q + 1), q])
        markers = frozenset(i for i in J if c[i] <= q + s)
        if markers:
            m = rng.choice(sorted(markers))
            table = lookup(L, X, m, M, min(s, L + 1), markers)
            for z in one.vectors(J, L):
                D = sum(z)
                d = q - s - L + D
                if d < 0 or D - z[m] > s + q - c[m]:
                    continue
                for i in X:
                    for delta in sorted({0, d // 2, d}):
                        x = list(z)
                        for j in X:
                            x[j] = c[j]
                        x[i] -= d - delta
                        x[min(X - {i})] -= delta
                        row = sum(
                            (u if u <= L else 4 if c[j] - u >= q else 3) << (3 * j)
                            for j, u in enumerate(x)
                        )
                        assert row in table, (x, c, X, m, L, s)
                        check(x, c, L, K, table[row], cnt)
        if len(M) in (3, 4):
            H = frozenset(rng.sample(sorted(T - M), 3))
            i = rng.choice(sorted(H))
            if c[i] < q + 3:
                continue
            x = [c[j] if j in H else 0 for j in T]
            x[i] -= q + 1
            for j in rng.choices(sorted(M), k=L):
                x[j] += 1
            flags = (
                one.zeroes(H - {i})
                | one.zeroes(M)
                | one.zeroes(frozenset(j for j in T if not x[j]))
            )
            check(x, c, L, K, flags, cnt)
            cnt["shared"] += 1
    print(L, dict(cnt), flush=True)


if __name__ == "__main__":
    for L in (1, 2):
        run(L)
