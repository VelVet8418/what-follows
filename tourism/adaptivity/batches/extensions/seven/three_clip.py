# See THREE.md. SPDX-License-Identifier: MIT
"""Small repeated minima after disjoint reduction. See THREE.md."""

from itertools import combinations, combinations_with_replacement, product
from functools import cache
from collections import Counter, defaultdict


def test(passes, c, q):
    c = c + (q,)
    z = list(passes)
    edges = []
    for x in z:
        raw = set()
        for i in range(7):
            for j in range(7):
                if i == j or x[i] == 0 or x[j] == c[j]:
                    continue
                y = list(x)
                y[i] -= 1
                y[j] += 1
                if tuple(y) not in passes:
                    raw.add(frozenset([i, j]))
        edges.append(raw)

    def groups(I, Q):
        D = {}
        for i in I:
            D.setdefault(tuple(z[i][q] for q in Q), []).append(i)
        return D.values()

    R = frozenset(range(7))
    I = tuple(range(len(z)))

    def tree(I, H):
        if len(H) == 3:
            return not any(e <= H for i in I for e in edges[i])
        return any(all(tree(g, H - {j}) for g in groups(I, [j])) for j in H)

    return tree(I, R)


def classes(L, K, t):
    assert L == 3 and K == 5 and t[-5:] == (4,) * 5
    n = 7 - len(t)
    C = L + K + 2
    for k in range(max(0, n - 3), min(3, n) + 1):
        d = defaultdict(set)
        for x in product(*(range(a + 1) for a in t)):
            y = tuple(a - b for a, b in zip(t, x))
            a = L - sum(sorted(x)[: 4 - n + k])
            b = K - sum(sorted(y)[: 4 - k])
            if a < 0 or b < 0:
                continue
            for loss in product(range(b + 1), repeat=k):
                if sum(loss) > b:
                    continue
                for gain in product(range(a + 1), repeat=n - k):
                    if sum(gain) <= a:
                        d[sum(x) + sum(gain) - sum(loss)].add(
                            tuple(C - i for i in loss) + gain + x
                        )
        for r, h in sorted(d.items()):
            yield k, r, h


def compatible(s, t, n, C):
    I, r = s
    J, u = t
    # c(I)-c(J)=u-r, c_i>=C, descending.
    dif = 0
    lo = True
    hi = True
    for j in range(n):
        dif += (j in I) - (j in J)
        if dif < 0:
            lo = False
        if dif > 0:
            hi = False
    return (not lo or u - r >= dif * C) and (not hi or u - r <= dif * C)


def maximal(G, P, X, R=0):
    if not P:
        if not X:
            yield R
        return
    j = ((P | X) & -(P | X)).bit_length() - 1
    T = P & ~G[j]
    while T:
        bit = T & -T
        T ^= bit
        i = bit.bit_length() - 1
        yield from maximal(G, P & G[i], X & G[i], R | bit)
        P ^= bit
        X |= bit


def universe(L, K, t):
    n = 7 - len(t)
    C = L + K + 2
    c = (C,) * n + t
    types = []
    for k, r, h in classes(L, K, t):
        if n and not test(h, c[:-1], c[-1]):
            continue
        for I in combinations(range(n), k):
            perm = I + tuple(i for i in range(n) if i not in I) + tuple(range(n, 7))
            inv = tuple(map(perm.index, range(7)))
            H = {tuple(x[i] for i in inv) for x in h}
            types.append(((I, r), H))
    G = [
        sum(1 << j for j, (b, _) in enumerate(types) if i != j and compatible(a, b, n, C))
        for i, (a, _) in enumerate(types)
    ]
    return types, G


def bits(m):
    while m:
        b = m & -m
        m ^= b
        yield b.bit_length() - 1


def check(L, K, t):
    n = 7 - len(t)
    C = L + K + 2
    c = (C,) * n + t
    T, G = universe(L, K, t)
    pairs = list(combinations(range(7), 2))
    opens = [
        sum(1 << i for i in a)
        for size in (2, 1, 3, 0, 4, 5)
        for a in combinations(range(7), size)
    ]
    edges = [0] * len(pairs)
    ans = [defaultdict(int) for _ in range(7)]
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
            all(tree(H ^ (1 << i), I & g) for g in ans[i].values() if I & g) for i in bits(H)
        )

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
    for n in (2, 1, 0):
        cnt = Counter()
        for t in combinations_with_replacement(range(4, 10), 2 - n):
            cnt.update(check(3, 5, t[::-1] + (4,) * 5))
            cnt["tails"] += 1
        print(n, dict(cnt), flush=True)
    print("exceptions 0")
