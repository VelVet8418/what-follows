# See UPPER.md. SPDX-License-Identifier: MIT
"""See UPPER.md. The small family probes use zero-based indices."""

from collections import Counter
from functools import cache
from majority import FIRST, S, mask, safe, ideals, probes


def expand(f, l, h, root=None):
    out = []
    for x in f:
        out.append(
            (x, 6, 0, safe(x, 6, x in l, frozenset()) | safe(S - x, 6, x in h, frozenset()))
        )
        if x in l | h:
            continue
        for a, o in [(x, 1), (S - x, -1)]:
            for m in a:
                b = a - {m}
                if any(
                    ((b | {j}) if o == 1 else S - b - {j}) not in (f - l if o == 1 else f - h)
                    for j in S - a
                    if j > m
                ):
                    continue
                if any(
                    all(j <= k for j, k in zip(sorted(z), sorted(b)))
                    for z in (l if o == 1 else [S - t for t in h])
                ):
                    continue
                # An ordinary opposite witness with a certified larger nonroot
                # entry can use the first-question lemma.
                opposite = S - a
                lows = l if o == -1 else {S - t for t in h}
                if root in opposite and any(
                    (opposite - {i}) | {j} in lows
                    for i in opposite - {root}
                    for j in a
                    if min(opposite) < i < j
                ):
                    out.append((x, m, o, safe(opposite, 6, True, frozenset())))
                    continue
                out.append((x, m, o, safe(b | {6}, m, False, frozenset())))
    return out


def comp(c, d, i, l, h, side):
    x, m, u, p = c
    z, n, v, g = d
    if x in l or z in h:
        return False
    if side and not ((side == 1 and v == 1) or (side == -1 and u == -1)):
        return False
    if side and not u and not v:
        return False
    if i not in [m, n] and all(j <= k for j, k in zip(sorted(z)[:2], sorted(x - {i}))):
        return False
    return True


def check(f, l, h, root=None):
    states = expand(f, l, h, root)
    for first, pairs in FIRST:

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


def main():
    order = ideals()
    counts = Counter()
    for f in {u - v for u in order for v in order if v < u}:
        counts["families"] += 1
        if not probes(f, f, f):
            continue
        counts["preliminary"] += 1
        for l in {f - u for u in order}:
            for h in {f & u for u in order}:
                if l & h or not probes(f, l, h):
                    continue
                counts["orientations"] += 1
                if check(f, l, h):
                    continue
                counts["root cases"] += 1
                for root in roots(f, l, h):
                    counts["roots"] += 1
                    if not check(f, l, h, root):
                        raise AssertionError((f, l, h, root))
    print(dict(counts))
    print("exceptions 0")


if __name__ == "__main__":
    main()
