# See BALANCED.md. SPDX-License-Identifier: MIT
"""Balanced repeated minimum. See BALANCED.md."""

from majority import *


def families():
    p = ideals()
    for h in {u - v for u in p for v in p if v < u}:
        if not probes(h, h, h):
            continue
        base, extra = groups(h)
        forced = [g for g in extra if any(m == 5 for x, m in g)]
        rest = [g for g in extra if g not in forced]
        base = base.union(*forced)
        if not symmetric(base, frozenset({5, 6})):
            continue
        for more in subsets(rest):
            st = base.union(*more)
            if not order_check(st):
                continue
            yield st


from equal_min import options
from opspec import options as constrained
from visible import symmetric as perm


def zero(st, mi):
    first = {x for x, m in st}
    markers = {m for x, m in st}
    cand = []
    for x in first:
        if not mi - x:
            continue
        if any(
            not perm(st, frozenset(range(i, j + 1)))
            for y in first
            if le(x, y)
            for i, j in zip(sorted(x), sorted(y))
            if i < j
        ):
            continue
        if any(
            not any(((x - {i}) | {m}, n) in st for n in mi - x - {m})
            for i in x
            for m in markers - x
            if m < i and mi - x - {m}
        ):
            continue
        cand.append(x)
    for z in subsets(cand):
        if all(not le(x, y) or y in z for x in z for y in first):
            if all(
                not ((x - {i}) | {j}) in first or ((x - {i}) | {j}) in z
                for x in z
                for i in x & mi
                for j in mi - x
            ):
                yield z


def plans(st, mi, lx, ly, sx=frozenset(), sy=frozenset(), a=frozenset()):
    rows = {}
    for x, m in st:
        y = T - x - {m}
        p = safe(x, m, x in lx or x in a, mi if x in sx else frozenset()) | safe(
            y, m, y in ly, mi if y in sy else frozenset()
        )
        for s in (mask(x), mask(x | {m})):
            rows[s] = rows.get(s, p) & p
        if m in mi and x not in lx:
            for i in x & mi:
                k = mask(x - {i})
                pp = (
                    p
                    | safe(x - {i} | {m}, i, False, frozenset())
                    | mask(j for j, a in enumerate(PAIRS) if set(a) == {i, m})
                )
                rows[k] = rows.get(k, pp) & pp
    for first, possible in FIRST:
        ans = {}
        for s, p in rows.items():
            k = s & first
            ans[k] = ans.get(k, possible) & p
            if not ans[k]:
                break
        else:
            return True
    return False


def run():
    cnt = Counter()
    for st in families():
        cnt["ordered"] += 1
        v = frozenset((T - x - {m}, m) for x, m in st)
        xx = Counter(x for x, m in st)
        yy = Counter(x for x, m in v)
        if not options(st, set(xx), set(yy)):
            continue
        for i in range(5, -1, -1):
            mi = frozenset(range(i, 7))
            if not symmetric(st, mi):
                break
            if plans(st, mi, set(), set()):
                continue
            cnt["potential"] += 1
            left = list(zero(st, mi))
            right = list(zero(v, mi))
            if not options(st, frozenset().union(*left), frozenset().union(*right)):
                continue
            cnt["loose"] += 1
            for lx in left:
                for ly in right:
                    if any(T - x - {m} in ly for x, m in st if m in mi and x in lx):
                        continue
                    if plans(st, mi, lx, ly):
                        continue
                    roots = constrained(st, lx, ly, mi)
                    if not roots:
                        continue
                    cnt["root"] += 1
                    for r in roots:

                        def req(st, xx, lx, ly):
                            return {
                                x
                                for x in required(st, xx, r) - lx
                                if len(mi - x) >= 2
                                and not any(T - x - {j} in ly for j in mi - x)
                                and any(
                                    ((x - {i}) | {m}, i) not in st
                                    for i in x - {r}
                                    for m in T - x
                                    if (x, m) in st
                                )
                            }

                        a = req(st, xx, lx, ly)
                        b = req(v, yy, ly, lx)
                        sx = {x for x in a if len(mi - x) >= 3}
                        sy = {y for y in b if len(mi - y) >= 3}
                        a -= sx
                        b -= sy
                        if any(xx[x] < 4 for x in a) or any(yy[y] < 4 for y in b):
                            continue
                        if plans(st, mi, lx, ly | b, sx, sy, a):
                            continue
                        raise AssertionError((st, mi, lx, ly, r))
    print(dict(cnt))
    print("exceptions 0")


if __name__ == "__main__":
    run()
