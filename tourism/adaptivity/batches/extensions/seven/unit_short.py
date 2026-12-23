# See UNIT_SHORT.md. SPDX-License-Identifier: MIT
from functools import cache
from majority import S, ideals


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
suffix = frozenset((3, 4, 5))


def adding(base):
    return frozenset(frozenset((*base, i)) for i in suffix)


special = adding((1, 2))
assert roots(special, special, frozenset()) == suffix
highs = set()
for f in {u - v for u in order for v in order if v < u} | {frozenset()}:
    cuts = {high: f - high for high in (f & t for t in order)}
    for h, l in cuts.items():
        rr = roots(f, l, h)
        if not rr:
            continue

        ties = frozenset((3, 4, 5))
        if any(
            (x - {a}) | {b} not in g
            for g in (f, h, l)
            for x in g
            for a in x & ties
            for b in ties - x
        ):
            continue
        if not frozenset([1, 2, 3]) in l:
            continue
        if top in f and top not in h:
            continue
        assert l == special
        highs.add(h)
assert highs == {frozenset(), adding((0, 2)), frozenset(S - x for x in special)}
assert sorted(suffix) == [3, 4, 5] and len(highs) == 3
print({"possible roots": sorted(suffix), "ordinary families": len(highs)})
print("exceptions 0")
