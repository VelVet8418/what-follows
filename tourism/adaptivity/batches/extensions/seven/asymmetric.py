# See ASYMMETRIC.md. SPDX-License-Identifier: MIT
"""Unequal slacks at the repeated-minimum overlap boundary. See ASYMMETRIC.md."""

from balanced import *
from endpoint import ordered_sets


def active(states, lx, mi, init=False):
    @cache
    def go(active, free):
        active = frozenset((x, m) for x, m in active if x & free and free - x - {m})
        if not active:
            return True
        if len(free) == 4:

            def ok(x, m, i):
                hidden = free - {i}
                y = T - x - {m}
                if (
                    len(mi) >= 5
                    and m in mi
                    and hidden <= mi
                    and len(hidden & x) == 1
                    and i not in x
                    and (init or x not in lx)
                ):
                    return True
                if m not in hidden:
                    return not hidden & x or hidden <= x
                if hidden - {m} <= x:
                    return (init or x not in lx or m not in mi) and all(
                        ((x | {m}) - {j}, j) in states for j in hidden
                    )
                return not hidden & x and (x in lx or all((x, j) in states for j in hidden))

            return any(all(ok(x, m, i) for x, m in active) for i in free)
        return any(ask(active, free, i) for i in free)

    def ask(active, free, i):
        return all(
            go(
                frozenset((x, m) for x, m in active if (2 if i == m else int(i in x)) == reply),
                free - {i},
            )
            for reply in range(3)
        )

    return frozenset(i for i in T if ask(states, T, i))


def afam():
    p = ideals()
    for h in {u - v for u in p for v in p if v < u}:
        base, extra = groups(h)
        for i in range(5, -1, -1):
            mi = frozenset(range(i, 7))
            if i == 5 and not probes(h, h, h):
                continue
            fixed = base.union(*(g for g in extra if any(m in mi for x, m in g)))
            swapped = frozenset(
                ((x ^ {6, j} if j != 6 and j in x else x), j) for x, m in base for j in mi
            )
            if not swapped <= fixed:
                break
            for choice in subsets([g for g in extra if not g <= fixed]):
                st = fixed.union(*choice)
                if not symmetric(st, mi) or not order_check(st):
                    continue
                yield st, mi


def run():
    cnt = Counter()
    for st, mi in afam():
        cnt["ordered"] += 1
        xx = Counter(x for x, m in st)
        if not active(st, set(xx), mi, True):
            continue
        if plans(st, mi, set(), set()):
            continue
        cnt["potential"] += 1
        for lx in ordered_sets(set(xx), frozenset()):
            if any((x - {u} | {v}) not in lx for x in lx for u in x & mi for v in mi - x):
                continue
            if plans(st, mi, lx, set()):
                continue
            roots = active(st, lx, mi)
            if not roots:
                continue
            cnt["root"] += 1
            for r in roots:
                a = {x for x in required(st, xx, r) - lx if mi - x}
                sx = {x for x in a if len(mi - x) >= 3}
                a -= sx
                if any(xx[x] < 4 for x in a):
                    continue
                rev = frozenset((T - x - {m}, m) for x, m in st)
                yy = Counter(y for y, m in rev)
                b = {
                    y
                    for y in required(rev, yy, r)
                    if not mi & y and not any(T - y - {j} in lx for j in mi - y)
                }
                sy = {y for y in b if len(mi - y) >= 3}
                b -= sy
                if any(yy[y] < 4 for y in b):
                    continue
                if plans(st, mi, lx, b, sx, sy, a):
                    continue
                raise AssertionError((st, mi, lx, r))
    print(dict(cnt))
    print("exceptions 0")


if __name__ == "__main__":
    run()
