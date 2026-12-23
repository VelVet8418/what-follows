# See BALANCED.md. SPDX-License-Identifier: MIT
from itertools import combinations, combinations_with_replacement, product
from collections import Counter, defaultdict
from functools import cache
from endpoint_two import maximal, bits
from endpoint_two import test


def patterns(t, L, K):
    C = L + K + 4
    A = L + 2
    assert sum(t[-2:]) == L + K
    n = 7 - len(t)
    c = (C,) * n + t
    for k in range(0, min(3, n) + 1):
        for deep in (0, 1):
            if k + deep > 3 or n - k > 3:
                continue
            d = defaultdict(set)
            for rows in product(*(range(a + 1) for a in t)):
                if (
                    sum(sorted(rows)[:-3]) > L
                    or sum(sorted(a - b for a, b in zip(t, rows))[:-3]) > K
                ):
                    continue
                for values in product(
                    *([range(A + 1, C + 1)] * k + [(A,)] * deep + [range(A)] * (n - k - deep))
                ):
                    x = values + rows
                    if sum(sorted(x)[:4]) > L or sum(sorted(a - b for a, b in zip(c, x))[:4]) > K:
                        continue
                    d[sum(x) - C * k - A * deep].add(x)
            for r, h in d.items():
                yield k, deep, r, h


def ge(I, r, J, u, n, C):
    # c(I)+r > c(J)+u universally
    dif = 0
    for j in range(n):
        dif += (j in I) - (j in J)
        if dif < 0:
            return False
    return C * dif + r > u


def universe(t, L, K):
    C = L + K + 4
    A = L + 2
    n = 7 - len(t)
    c = (C,) * n + t
    T = []
    for k, deep, r, h in patterns(t, L, K):
        if n >= 3 and not test(h, c[:-1], c[-1]):
            continue
        for I in combinations(range(n), k):
            for D in combinations(set(range(n)) - set(I), deep):
                perm = I + D + tuple(i for i in range(n) if i not in I + D) + tuple(range(n, 7))
                inv = tuple(map(perm.index, range(7)))
                H = {tuple(x[i] for i in inv) for x in h}
                T.append(((I, D, r), H))

    def compatible(a, b):
        I, D, r = a
        J, E, u = b
        return not (
            ge(I, r + A * len(D), J + E, u - (K + 2) * len(E), n, C)
            or ge(J, u + A * len(E), I + D, r - (K + 2) * len(D), n, C)
        )

    G = [
        sum(1 << j for j, (b, _) in enumerate(T) if i != j and compatible(a, b))
        for i, (a, _) in enumerate(T)
    ]
    return T, G


def check(t, L, K):
    n = 7 - len(t)
    C = L + K + 4
    c = (C,) * n + t
    T, G = universe(t, L, K)
    pairs = list(combinations(range(7), 2))
    opens = [
        sum(1 << i for i in a)
        for size in (2, 1, 3, 0, 4, 5)
        for a in combinations(range(7), size)
    ]
    edges = [0] * len(pairs)
    ans = [defaultdict(int) for _ in range(7)]
    fine = [defaultdict(int) for _ in range(7)]
    failures = [0] * 128
    blocks = []
    counter = Counter()
    for j, (kind, h) in enumerate(T):
        block = 0
        for x in h:
            r = 1 << counter["rows"]
            counter["rows"] += 1
            block |= r
            for i in range(7):
                ans[i][x[i]] |= r
            for i in range(7):
                fine[i][-j - 1 if i < n and x[i] == L + 2 else x[i]] |= r
            broken = 0
            for k, (i, l) in enumerate(pairs):
                for d in (-1, 1):
                    if 0 <= x[i] + d <= c[i] and 0 <= x[l] - d <= c[l]:
                        y = list(x)
                        y[i] += d
                        y[l] -= d
                        if tuple(y) not in h:
                            broken |= 1 << k
                            break

            for k in bits(broken):
                edges[k] |= r
        blocks.append(block)
    allrows = (1 << counter["rows"]) - 1
    for H in range(128):
        if H.bit_count() == 3:
            for k, (i, l) in enumerate(pairs):
                if (H >> i) & (H >> l) & 1:
                    failures[H] |= edges[k]

    def groups(a, I):
        if not a:
            yield I
            return
        b = a & -a
        for g in ans[b.bit_length() - 1].values():
            if I & g:
                yield from groups(a ^ b, I & g)

    tests = []
    for a in opens:
        target = [k for k, (i, l) in enumerate(pairs) if not ((a >> i | a >> l) & 1)]
        req = []
        for group in groups(a, allrows):
            if all(group & edges[k] for k in target):
                req.append(sorted((group & edges[k] for k in target), key=int.bit_count))
        if not req:
            counter["easy"] += 1
            return counter
        tests.append(req)

    @cache
    def tree(H, I):
        if H.bit_count() == 3:
            return not failures[H] & I
        return any(
            all(tree(H ^ (1 << i), I & g) for g in fine[i].values() if I & g) for i in bits(H)
        )

    tests.sort(key=len)

    @cache
    def visit(M):
        I = sum(blocks[i] for i in bits(M))
        if any(all(any(not (g & I) for g in req) for req in test) for test in tests):
            counter["plan"] += 1
            return
        if tree(127, I):
            print("unresolved", L, K, t, [T[i][0] for i in bits(M)], flush=True)
            raise AssertionError()
        counter["split"] += 1
        core = M
        survivors = I
        for i in bits(M):
            if not tree(127, survivors ^ blocks[i]):
                core ^= 1 << i
                survivors ^= blocks[i]
        for i in bits(core):
            visit(M ^ (1 << i))

    for M in maximal(G, (1 << len(T)) - 1, 0):
        visit(M)
    tree.cache_clear()
    visit.cache_clear()
    return counter


if __name__ == "__main__":
    for q in (1, 2):
        for n in reversed(range(6)):
            cnt = Counter()
            for small in combinations_with_replacement(range(q, 2 * q + 4), 5 - n):
                cnt.update(check(small[::-1] + (q, q), q, q))
                cnt["tails"] += 1
            print(q, n, dict(cnt), flush=True)
    print("exceptions 0")
