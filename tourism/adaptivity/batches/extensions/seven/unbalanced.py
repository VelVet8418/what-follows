"""See UNBALANCED.md. Finite implications, no numerical capacity cutoff."""

from collections import Counter
from functools import cache
from majority import (
    T,
    FIRST,
    groups,
    ideals,
    le,
    mask,
    order_check,
    plan,
    probes,
    required,
    safe,
    subsets,
)
from visible import four, symmetric


def options(states, loose, visible=frozenset()):
    @cache
    def go(active, free):
        active = frozenset((x, m) for x, m in active if x & free and free - x - {m})
        if not active:
            return True
        if len(free) == 4:

            def ok(x, m, i):
                hidden = free - {i}
                if m not in hidden:
                    return not hidden & x or hidden <= x
                if hidden - {m} <= x:
                    return x not in visible and all(
                        ((x | {m}) - {j}, j) in states for j in hidden
                    )
                return not hidden & x and (x in loose or all((x, j) in states for j in hidden))

            return any(all(ok(x, m, i) for x, m in active) for i in free)
        return any(ask(active, free, i) for i in free)

    def ask(active, free, i):
        return all(
            go(
                frozenset(
                    (x, m) for x, m in active if (2 if i == m else int(i in x)) == reply
                ),
                free - {i},
            )
            for reply in range(3)
        )

    return frozenset(i for i in T if ask(states, T, i))


def two_reports(states, loose, visible, reverse_loose):
    rows = {}
    for x, m in states:
        y = T - x - {m}
        pairs = safe(x, m, x in loose, frozenset())
        pairs |= safe(y, m, y in reverse_loose, frozenset())
        for a in (mask(x), mask(x | {m})):
            for b in [mask(x)] if x in visible else map(mask, subsets(x)):
                rows[a, b] = rows.get((a, b), pairs) & pairs
    for first, possible in FIRST:
        by_answer = {}
        for (a, b), pairs in rows.items():
            key = (a & first, b & first)
            by_answer[key] = by_answer.get(key, possible) & pairs
            if not by_answer[key]:
                break
        else:
            return True
    return False


def finish(states, counts):
    xx = Counter(x for x, m in states)
    rev = frozenset((T - x - {m}, m) for x, m in states)
    yy = Counter(y for y, m in rev)
    for loose in subsets(xx):
        if any(le(x, y) and y not in loose for x in loose for y in xx):
            continue
        if any(
            le(four(x), four(y)) and y not in loose for x in loose if xx[x] < 4 for y in xx
        ):
            continue
        counts["loose choices"] += 1
        if plan(states, loose):
            continue
        for r in options(states, loose):
            counts["roots"] += 1
            need = required(states, xx, r) - loose
            if need:
                for end in range(2, 7):
                    for start in range(end - 2, -1, -1):
                        ties = frozenset(range(start, end + 1))
                        if not symmetric(states, ties):
                            break
                        if any(len(ties - x) < 3 for x in need):
                            continue
                        counts["tie plans"] += 1
                        if not plan(states, loose, frozenset(), ties, (need, frozenset())):
                            raise AssertionError((states, loose, r, ties))
                continue
            counts["reverse roots"] += 1
            strong = {
                y
                for y in yy
                if r in y
                and sum(
                    (r < m or ((y - {r}) | {m}, r) not in rev)
                    and all(((y - {i}) | {m}, i) not in rev for i in y - {r})
                    for m in T - y
                    if (y, m) in rev
                )
                >= 2
            }
            for weak in subsets(strong):
                if any(yy[y] < 4 for y in strong - weak):
                    continue
                seeds = {x for x, m in states if T - x - {m} in weak}
                seeds |= {x for x in loose if xx[x] < 4}
                if seeds - loose:
                    continue
                visible = {x for x in xx if any(le(v, x) for v in seeds)}
                if r not in options(states, loose, visible):
                    continue
                counts["final plans"] += 1
                if plan(states, loose, strong - weak):
                    continue
                counts["two reports"] += 1
                if not two_reports(states, loose, visible, strong - weak):
                    raise AssertionError((states, loose, r, weak, visible))


def main():
    p = ideals()
    counts = Counter()
    for h in {u - v for u in p for v in p if v < u}:
        if not probes(h, h, h):
            continue
        counts["preliminary probe"] += 1
        base, extra = groups(h)
        if plan(base.union(*extra)):
            continue
        counts["expanded families"] += 1
        for choice in subsets(extra):
            counts["patterns"] += 1
            states = base.union(*choice)
            if not order_check(states):
                continue
            counts["order-compatible patterns"] += 1
            if plan(states) or not options(states, {x for x, m in states}):
                continue
            counts["residual"] += 1
            finish(states, counts)
    print(dict(counts))
    print("exceptions 0")


if __name__ == "__main__":
    main()
