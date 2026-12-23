# See BALANCED.md. SPDX-License-Identifier: MIT
"""Root and second-query probe for repeated minima. See BALANCED.md."""

from collections import Counter
from functools import cache
from majority import T, S, plan, subsets, groups, order_check, le, required, probes, ideals
from visible import symmetric


def options(states, lx, ly, mi):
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

        def ok(i):
            if len(free) != 6:
                return True
            for x, m in active:
                y = T - x - {m}
                if m not in mi:
                    continue
                if (
                    y in ly
                    and not mi & x
                    and i in x
                    and T - free <= x
                    and any(((x - {j}) | {m}, j) not in states for j in free & x)
                ):
                    return False
                if (
                    x in lx
                    and not mi & y
                    and i in y
                    and T - free <= y
                    and any((x, j) not in states for j in free & y)
                ):
                    return False
            return True

        return any(ok(i) and ask(active, free, i) for i in free)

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
