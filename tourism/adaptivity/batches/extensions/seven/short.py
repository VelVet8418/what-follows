# See SHORT.md. SPDX-License-Identifier: MIT
"""B=p+q, 4<=L, q>=2L+2, p>q. See SHORT.md."""

from majority import *
from collections import Counter
from majority import FIRST, S, mask, safe, ideals, probes


def expand(family, low, high, tied, endpoint=False):
    out = []
    for x in family:
        out.append(
            (x, 6, 0, safe(x, 6, x in low, frozenset()) | safe(S - x, 6, x in high, frozenset()))
        )
        if endpoint and x == {0, 1, 2}:
            for k in x:
                pairs = mask(
                    i
                    for i, pair in enumerate(PAIRS)
                    if set(pair) <= x - {k} or set(pair) <= {3, 4, 6} or set(pair) == {5, 6}
                )
                out.append((x, 5, -2, pairs))
        if x in high:
            continue
        for a, side in ((x, 1), (S - x, -1)):
            for m in a:
                if (endpoint or x in low) and side == -1:
                    continue
                b = a - {m}
                if any(
                    ((b | {j}) if side == 1 else S - b - {j})
                    not in (family if side == 1 else family - high)
                    for j in S - a
                    if j > m
                ):
                    continue
                if side == -1 and any(
                    all(j <= k for j, k in zip(sorted(S - t), sorted(b))) for t in high
                ):
                    continue
                out.append((x, m, side, safe(b | {6}, m, x in low and side == 1, frozenset())))
    return out


def compatible(c, d, i, low, high, side, tied):
    x, m, u, _ = c
    z, n, v, _ = d
    if x in low and i != m and (u == 1 or i not in tied or (z not in low and i != n)):
        return False
    if z in high and (i not in tied or (x not in high and i != m)):
        return False
    if (
        i not in tied
        and side in (-1, 1)
        and not ((side == 1 and v == 1) or (side == -1 and u == -1))
    ):
        return False
    if i not in (m, n):
        if not z & tied and all(j <= k for j, k in zip(sorted(z)[:2], sorted(x - {i}))):
            return False
        if not (S - x) & tied and all(
            j <= k for j, k in zip(sorted(S - x)[:2], sorted(S - z - {i}))
        ):
            return False
    return True


def projected(family, low, tied, st, endpoint=False):
    high = frozenset()
    states = [
        (x, m, side, b)
        for x, m, side, b in expand(family, low, high, tied, endpoint)
        if side == -2 or (x if side != 1 else x - {m} | {6}, m) in st
    ]
    for first, pairs in FIRST:

        def ok(side):
            rows = {}
            for c in states:
                if side == 2 and c[2] != 1:
                    continue
                if side == 1 and c[2] == 1 and c[0] in low and c[1] not in tied:
                    continue
                if side == 1 and c[2] == -2:
                    continue
                if side and c[2] == -side:
                    continue
                key = mask(c[0]) & first
                rows.setdefault(key, []).append(c)
            for key, group in rows.items():
                common = pairs
                for c in group:
                    common &= c[-1]
                    if not common:
                        return False
                for i in S:
                    smaller = key - (1 << i)
                    if key >> i & 1 and smaller in rows:
                        common = pairs
                        for c in group:
                            for d in rows[smaller]:
                                if compatible(c, d, i, low, high, side, tied):
                                    common &= c[-1] & d[-1]
                                    if not common:
                                        return False
            return True

        if (ok(1) and ok(-1) and ok(2)) if first >> 6 else ok(0):
            return True
    return False


def samples():
    order = ideals()
    for family in {u - v for u in order for v in order if v < u}:
        if not probes(family, family, family):
            continue
        for low in {family - u for u in order}:
            if not probes(family, low, frozenset()):
                continue
            for start in range(5, -1, -1):
                tied = frozenset(range(start, 6))
                if any(
                    (x - {a}) | {b} not in group
                    for group in (family, low)
                    for x in group
                    for a in x & tied
                    for b in tied - x
                ):
                    break
                yield family, low, tied


def options(st, low, extra=False):
    @cache
    def go(active, F):
        active = frozenset((x, m) for x, m in active if x & F and F - x - {m})
        if not active:
            return True
        if len(F) == 4:

            def ok(x, m, i):
                z = F - {i}
                if m not in z:
                    return z <= x or not z & x
                if z - {m} <= x:
                    return False
                return not z & x and (x in low or all((x, j) in st for j in z))

            return any(all(ok(x, m, i) for x, m in active) for i in F)
        return any(ask(active, F, i) for i in F)

    def ask(active, F, i):
        a = {}
        for x, m in active:
            a.setdefault(2 + int(extra and 6 in x) if i == m else int(i in x), set()).add((x, m))
        return all(go(frozenset(g), F - {i}) for g in a.values())

    return {i for i in T if ask(st, T, i)}


def run():
    cnt = Counter()
    for f, l, t in samples():
        cnt["plans"] += 1
        base, extra = groups(f)
        top = base.union(*extra)
        if f - l == {frozenset({0, 1, 2})} and t == {5}:
            cnt["endpoints"] += 1
            if not projected(f, l, t, top, True):
                raise ValueError((f, l, t))
        if projected(f, l, t, top):
            continue
        cnt["expand"] += 1
        for e in subsets(extra):
            s = base.union(*e)
            if not order_check(s):
                continue
            cnt["all"] += 1
            if projected(f, l, t, s):
                continue
            cnt["need"] += 1
            w = l | {x for x, m in s if 6 in x and x - {6} | {m} in l}
            r = options(s, w, True)
            if not r:
                continue
            cnt["roots"] += 1
            xx = Counter(x for x, m in s)
            for i in r:
                if any(
                    6 not in x and 2 <= n < 4 and i in x and x not in l for x, n in xx.items()
                ):
                    continue
                cnt["other"] += 1
                if cnt["other"] <= 5:
                    print(f, l, t, s, i)
    print(dict(cnt))
    if cnt["other"]:
        raise AssertionError()
    print("exceptions 0")


if __name__ == "__main__":
    run()
