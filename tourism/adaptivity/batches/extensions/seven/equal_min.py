"""Finite probe for L=K=q, p>q. See EQUAL_MIN.md."""

from collections import Counter
from functools import cache
from majority import T, S, plan, subsets, groups, order_check, le, required, probes, ideals
from visible import symmetric


def options(states, lx, ly):
    @cache
    def go(active, free):
        active = frozenset((x, m) for x, m in active if x & free and free - x - {m})
        if not active:
            return True
        if len(free) == 4:

            def ok(x, m, i):
                hidden = free - {i}
                y = T - x - {m}
                if m not in hidden:
                    return not hidden & x or hidden <= x
                if hidden - {m} <= x:
                    return y in ly or all(((x | {m}) - {j}, j) in states for j in hidden)
                return not hidden & x and (x in lx or all((x, j) in states for j in hidden))

            return any(all(ok(x, m, i) for x, m in active) for i in free)
        return any(ask(active, free, i) for i in free)

    def ask(active, free, i):
        return all(
            go(
                frozenset(
                    (x, m)
                    for x, m in active
                    if (2 + int(6 in x) if i == m else int(i in x)) == reply
                ),
                free - {i},
            )
            for reply in range(4)
        )

    return frozenset(i for i in T if ask(states, T, i))


def zero_sets(st):
    first = {x for x, m in st}
    markers = {m for x, m in st}
    eligible = []
    for x in first:
        if 6 in x or any(le(x, y) and 6 in y for y in first):
            continue
        if any(((x - {i}) | {m}, 6) not in st for i in x for m in markers - x if m < i):
            continue
        eligible.append(x)
    for zero in subsets(eligible):
        if any(le(x, y) and y not in zero for x in zero for y in first):
            continue
        if any(
            not symmetric(st, frozenset(range(i, j + 1)))
            for x in zero
            for y in zero
            if le(x, y)
            for i, j in zip(sorted(x), sorted(y))
            if i < j
        ):
            continue
        yield zero


def run(st, cnt):
    v = frozenset((T - x - {m}, m) for x, m in st)
    xx = Counter(x for x, m in st)
    yy = Counter(y for y, m in v)
    left = list(zero_sets(st))
    right = list(zero_sets(v))
    if not options(st, frozenset().union(*left), frozenset().union(*right)):
        return
    cnt["preliminary"] += 1
    for lx in left:
        for ly in right:
            if any(S - x in ly for x in lx):
                continue
            if plan(st, lx, ly):
                continue
            roots = options(st, lx, ly)
            if not roots:
                continue
            cnt["rooted"] += 1
            for r in roots:
                a = {
                    x
                    for x in required(st, xx, r) - lx
                    if 6 not in x
                    and any(
                        ((x - {i}) | {m}, i) not in st
                        for i in x - {r}
                        for m in T - x - {6}
                        if (x, m) in st
                    )
                }
                b = {
                    y
                    for y in required(v, yy, r) - ly
                    if 6 not in y
                    and any(
                        ((y - {i}) | {m}, i) not in v
                        for i in y - {r}
                        for m in T - y - {6}
                        if (y, m) in v
                    )
                }
                if any(xx[x] < 4 for x in a) or any(yy[y] < 4 for y in b):
                    continue
                if plan(st, lx | a, ly | b):
                    continue

                raise AssertionError((st, r, lx, ly))


def main():
    p = ideals()
    counts = Counter()
    for h in {u - v for u in p for v in p if v < u}:
        if not probes(h, h, h):
            continue
        counts["preliminary families"] += 1
        base, extra = groups(h)
        if plan(base.union(*extra)):
            continue
        counts["expanded families"] += 1
        for choice in subsets(extra):
            counts["patterns"] += 1
            states = base.union(*choice)
            if not order_check(states):
                continue
            counts["order compatible"] += 1
            if not plan(states):
                run(states, counts)
    print(dict(counts))
    print("exceptions 0")


if __name__ == "__main__":
    main()
