# See ONE_SLACK.md. SPDX-License-Identifier: MIT
from collections import Counter
from functools import cache
from majority import FIRST, S, mask, safe, ideals, probes


def expand(f, l, h):
    out = []
    for x in f:
        out.append(
            (x, 6, 0, safe(x, 6, x in l, frozenset()) | safe(S - x, 6, x in h, frozenset()))
        )
    return out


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


from majority import PAIRS


def valid(G, tt):
    return all((x - {i}) | {j} in G for x in G for i in x & tt for j in tt - x)


def le(x, y):
    return all(i <= j for i, j in zip(sorted(x), sorted(y)))


@cache
def linked(g):
    edges = {
        (i, j) for x in g for y in g if le(x, y) for i, j in zip(sorted(x), sorted(y)) if i < j
    }
    return frozenset(i for a, b in edges for i in range(a, b))


def tieok(g, lc):
    return all(
        (x - {i}) | {j} in g
        for x in g
        for a in lc
        for i, j in [(a, a + 1), (a + 1, a)]
        if i in x and j not in x
    )


def records(f, l, h, ties, near, cross, additional=None):
    states = []

    def add(x, w, p, k=6, tag=None):
        bit = mask(x) | (mask(w) << 7)
        if k < 6:
            bit |= 1 << (7 + k)
        zeros = S | {6}
        zeros = zeros - x - set(w)
        p |= mask(i for i, ab in enumerate(PAIRS) if set(ab) <= zeros)
        states.append((bit, p, k, tag))

    for x, _, _, p in expand(f, l, h if additional is None else frozenset()):
        y = S - x
        for i in (y | {6}) if x not in h else {6}:
            add(x, {i}, p)
        add(x, set(), p | mask(i for i, ab in enumerate(PAIRS) if 6 in ab))
        if x in near:
            for k in x & ties:
                for i in y | {6}:
                    add(
                        x - {k},
                        {i, k},
                        p | mask(a for a, ab in enumerate(PAIRS) if set(ab) == {k, 6}),
                    )
        if x in h:
            for k in x:
                add(
                    x,
                    {6},
                    p | mask(i for i, (a, b) in enumerate(PAIRS) if a in y & ties and b == 6),
                    k,
                    "hi",
                )
                if k in ties:
                    add(x - {k}, {6}, p)
                    add(x - {k}, {k}, p)
                if k in ties or all((x - {k}) | {m} in near for m in ties - x):
                    add(x - {k}, {6, k}, p)
    for x, k in cross:
        y = S - x
        w = y & ties
        p = mask(
            i
            for i, (a, b) in enumerate(PAIRS)
            if {a, b} <= x - {k} or {a, b} <= w | {6} or {a, b} <= y - w
        )
        for i in w | {6}:
            add(x, {i}, p, k, "hi" if x in h else x)
    for z in near:
        for m in z & ties:
            a = z - {m}
            for j in S - z - ties:
                if a | {j} in f:
                    continue
                add(
                    a,
                    {6, j},
                    safe(a | {6}, m, False, frozenset())
                    | mask(i for i, ab in enumerate(PAIRS) if set(ab) == {6, m}),
                )
    if additional is not None:
        additional(add)
    return states


def plans(f, l, h, ties, near, cross, additional=None):
    states = records(f, l, h, ties, near, cross, additional)
    for first, pairs in FIRST:
        rows = {}
        for word, p, k, tag in states:
            r = word & (first | first << 7)
            if k < 6 and first >> k & 1:
                if tag == "hi":
                    r = (r, tag)
                else:
                    if len(ties) == 1:
                        r = (r, tag)
                    elif len(ties) == 2:
                        w = ties - tag
                        if len(w) == 2:
                            z = (r, "other", 99)
                            rows[z] = rows.get(z, pairs) & p
                            if not rows[z]:
                                break
                        r = (
                            r,
                            "other",
                            max(tag - ties - {k})
                            if len(w) == 1
                            else (min(S - ties - {k}) if min(S - ties - {k}) not in tag else 99),
                        )
                    else:
                        r = (r, "other")
            rows[r] = rows.get(r, pairs) & p
            if not rows[r]:
                break
        else:
            return True
    return False


def joint(f, h, ties, near, cross):
    @cache
    def go(active, cs, free, short):
        if len(free) == 3:
            active = frozenset(x for x in active if x & free and free - x)
        if not active and not cs:
            return True
        if len(free) == 3 and not cs and all(not t & free or free <= t for t in active):
            return True
        if len(free) == 3 and short:
            return False
        if len(free) == 2:
            return all((not t & free) or (free <= t and t in h) for t in active)
        rem = free | ({6} if not short else set())
        asked = S - free
        for i in rem:
            if any(i not in q for x, k, q in cs):
                continue
            if i == 6:
                if go(active, cs, free, True):
                    return True
                continue
            if all(
                go(
                    frozenset(x for x in active if (i in x) == side),
                    frozenset(
                        (x, k, q)
                        for x, k, q in cs
                        if i != k
                        and (i in x) == side
                        and not (i in ties - x and len(ties - x) == 1)
                        and not (side and len(x & asked) >= 1)
                    ),
                    free - {i},
                    short,
                )
                for side in (0, 1)
            ):
                return True
        return False

    cs = []
    for x, k in cross:
        y = S - x
        w = y & ties
        if len(w) < 3:
            cs.append((x, k, x | (w if len(w) == 1 else y - w)))
    return go(f, frozenset(cs), S, False)


@cache
def regular(active, free):
    if len(free) == 3:
        return all(not x & free or free <= x for x in active)
    return any(
        all(
            regular(frozenset(x for x in active if (i in x) == side), free - {i})
            for side in (0, 1)
        )
        for i in free
    )


def marker(l, i, cross, ties):
    free = (S | {6}) - {i}
    active = frozenset(x for x in l if i not in x)
    required = [x | {i} for x, k in cross if ties - x == {i}]
    return any(
        all(j in q for q in required)
        and all(
            regular(frozenset(x for x in active if (j in x) == side), free - {j})
            for side in (0, 1)
        )
        for j in free
    )


order = ideals()


def source(larger):
    for f in {u - v for u in order for v in order if v < u} | {frozenset()}:
        for h in {f & t for t in order}:
            l = f - h
            if not probes(f, f, frozenset() if larger else h):
                continue
            for j in range(5, -1, -1):
                ties = frozenset(range(j, 6))
                if any(not valid(g, ties) for g in (f, h, l)):
                    break
                yield f, l, h, ties


def retained(cc, larger=False):
    """Allow a hidden marker with two X positions only for the unit minimum."""
    for f, l, h, ties in source(larger):
        allowed = frozenset() if larger else h
        cc["input"] += 1
        for H in order:
            if H & f != h or H - f not in order or H | f not in order or not valid(H, ties):
                continue
            for near in {l & i for i in order}:
                if not valid(near, ties):
                    continue
                lc = linked(near) | linked(h)
                if min(ties) - 1 in lc or not all(tieok(g, lc) for g in (H, near, f, h)):
                    continue
                cross = [
                    (x, k)
                    for x in H
                    if ties - x
                    for k in x
                    if (x - {k}) | {max(ties - x)} not in H | near
                ]
                if any(len(ties - x) == 1 and any(i < k for i in S - x) for x, k in cross):
                    continue
                if any(
                    x != z
                    and k == j
                    and len(ties - x) == len(ties - z) == 1
                    and ties - x == ties - z
                    and x in h
                    and z in h
                    for x, k in cross
                    for z, j in cross
                ):
                    continue
                if any(len(ties - x) >= 2 and len(ties) > len(ties - x) for x, k in cross):
                    continue
                forced = []
                for x, k in cross:
                    y = S - x
                    w = y & ties
                    if len(w) < 3:
                        forced.append(x | (w if len(w) == 1 else y - w))
                rr = set.intersection(set(roots(f, f, allowed)), *forced)
                if not any(marker(l, i, cross, ties) for i in rr):
                    continue
                if not joint(f, allowed, ties, near, cross):
                    continue
                cc["valid"] += 1
                yield f, l, h, ties, near, cross, H


if __name__ == "__main__":
    cc = Counter()
    for f, l, h, ties, near, cross, _ in retained(cc):
        if not plans(f, l, h, ties, near, cross):
            cc["special"] += 1
            group = frozenset((1, 2, 3))
            assert not cross and near == l == {frozenset((i, 4, 5)) for i in group}
            base = frozenset({frozenset((0, 4, 5))})
            assert (ties == {4, 5} and h == base) or (
                ties == {5} and h == base | {(group - {i}) | {5} for i in group}
            ), (ties, f, l, h)
    print(dict(cc))
    print("exceptions 0")
