# See UNIT_BOUND.md. SPDX-License-Identifier: MIT
from collections import Counter
from functools import cache
from majority import FIRST, S, mask, safe, ideals, probes


def expand(f, l, h, mode):
    out = []
    for x in f:
        out.append(
            (x, 6, 0, safe(x, 6, x in l, frozenset()) | safe(S - x, 6, x in h, frozenset()))
        )
        if mode == "top" and x == top:
            from majority import PAIRS

            for k in x:
                pairs = mask(
                    i
                    for i, ab in enumerate(PAIRS)
                    if set(ab) <= x - {k} or set(ab) <= {3, 4, 6} or set(ab) == {5, 6}
                )
                out.append((x, 5, -1, pairs))
    return out


def comp(c, d, i, l, h, side):
    x, m, u, p = c
    z, n, v, g = d
    if u == -1:
        return False
    if v == -1:
        return i == 5
    if (x in l and i != m and (i not in ties or (z not in l and i != n))) or (
        z in h and (i not in ties or (x not in h and i != m))
    ):
        return False
    if i not in ties and side and not ((side == 1 and v == 1) or (side == -1 and u == -1)):
        return False

    if (
        i not in [m, n]
        and all(j <= k for j, k in zip(sorted(z)[:2], sorted(x - {i})))
        and not z & ties
    ):
        return False
    if (
        i not in [m, n]
        and all(j <= k for j, k in zip(sorted(S - x)[:2], sorted(S - z - {i})))
        and not (S - x) & ties
    ):
        return False
    return True


def check(f, l, h, mode):
    states = expand(f, l, h, mode)
    for first, pairs in FIRST:
        if mode == "center" and (first.bit_count() > 3 or not first & 1 or not first & 32):
            continue

        def ok(side):
            rows = {}
            for c in states:
                if side and c[2] == -side:
                    continue
                k = mask(c[0]) & first
                rows.setdefault(k, []).append(c)
            for k, group in rows.items():
                s = pairs
                for c in group:
                    s &= c[-1]
                    if not s:
                        return False
                for i in S:
                    if k >> i & 1 and k - (1 << i) in rows:
                        s = pairs
                        for c in group:
                            for d in rows[k - (1 << i)]:
                                if comp(c, d, i, l, h, side):
                                    s &= c[-1] & d[-1]
                                    if not s:
                                        return False
            return True

        if (ok(1) and ok(-1)) if first >> 6 else ok(0):
            return True
    return False


def roots(f, l, h):
    @cache
    def go(active, free, short):
        if not active:
            return True
        if len(free) == 3:
            if all(not t & free or free <= t for t in active):
                return True
            if short:
                return False
        if len(free) == 2:
            return all((not t & free and t in l) or (free <= t and t in h) for t in active)
        return any(ask(active, free, i, short) for i in free)

    def ask(active, free, i, short):
        return all(
            go(frozenset(t for t in active if (i in t) == side), free - {i}, short)
            for side in (False, True)
        )

    return {i for i in S if ask(f, S, i, False)} | ({6} if go(f, S, True) else set())


top = frozenset((0, 1, 2))
order = ideals()
allx = max(order, key=len)
counts = Counter()
for f in {u - v for u in order for v in order if v < u} | {frozenset()}:
    cuts = {high: f - high for high in (f & t for t in order)}
    for h, l in cuts.items():
        rr = roots(f, l, h)
        if not rr:
            continue
        counts["probes"] += 1
        for j in range(5, -1, -1):
            ties = frozenset(range(j, 6))
            if any(
                (x - {a}) | {b} not in g
                for g in (f, h, l)
                for x in g
                for a in x & ties
                for b in ties - x
            ):
                break
            counts["canonical"] += 1
            assert check(f, l, h, "canonical"), (f, l, h, ties)
        ties = frozenset({5})
        modes = set()
        for t in range(1, 6):
            w = frozenset(range(t, 5))
            if any(
                (x - {i}) | {j} not in ff
                for ff in (f, l, h)
                for x in ff
                for i in x & w
                for j in w - x
            ):
                continue
            if any((x - {i}) | {5} not in f for x in h for i in x & w if 5 not in x):
                continue
            if any((x - {5}) | {i} not in f for x in l if 5 in x for i in w - x):
                continue
            for cut in order:
                if cut & f != h or cut | f not in order or cut - f not in order:
                    continue
                if any((x - {i}) | {j} not in cut for x in cut for i in x & w for j in w - x):
                    continue
                cross = [
                    (x, k)
                    for x in cut
                    if 5 not in x
                    for k in x
                    if k < t and (x - {k}) | {5} not in cut
                ]
                if not cross:
                    continue
                if not any(
                    all(
                        (r in (k, 5))
                        or (r in x and x in h)
                        or (r not in x and (x - {k}) | {5} in l)
                        for x, k in cross
                    )
                    for r in rr
                ):
                    continue
                if all(k == 0 for x, k in cross):
                    modes.add("center")
                if h == {top} and all(x == top for x, k in cross):
                    modes.add("top")
        for mode in modes:
            counts[mode] += 1
            assert check(f, l, h, mode), (mode, f, l, h)
print(dict(counts))
print("exceptions 0")
