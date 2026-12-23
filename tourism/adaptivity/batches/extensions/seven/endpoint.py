"""Finite check for L+K = 2q-1. See ENDPOINT.md."""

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
    required,
    safe,
    subsets,
)
from visible import four, symmetric


def options(states, loose, visible=frozenset(), init=False, shifted=False):
    @cache
    def go(active, free):
        active = frozenset((x, m) for x, m in active if x & free and free - x - {m})
        if not active:
            return True
        if len(free) == 4:

            def ok(x, m, i):
                hidden = free - {i}
                if unit and not shifted and m in mins and i not in x and x not in visible:
                    if hidden <= mins and m in hidden and len(hidden & x) == 1:
                        return True
                    if m not in hidden and len(hidden & x) == 1 and hidden & x <= mins:
                        return True
                if m not in hidden:
                    return not hidden & x or hidden <= x
                if hidden - {m} <= x:
                    if shifted:
                        return False
                    return (
                        init
                        or (x not in visible or (m not in mins and hidden - {m} <= mins))
                        and all(((x | {m}) - {j}, j) in states for j in hidden)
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
    for loose in ordered_sets(set(xx), frozenset()):
        if any(le(x, y) and y not in loose for x in loose for y in xx):
            continue
        if any(
            le(four(x), four(y)) and y not in loose for x in loose if xx[x] < 4 for y in xx
        ):
            continue
        if not all(
            (x ^ {6, j} if j != 6 and len(x & {6, j}) == 1 else x) in loose
            for x in loose
            for j in mins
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
                            raise AssertionError((mins, states, loose, r, ties))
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
                tiesY = {y for y in strong - weak if len(mins - y) >= 3}
                if any(yy[y] < 4 for y in strong - weak - tiesY):
                    continue
                seeds = {x for x, m in states if T - x - {m} in weak}
                seeds |= {x for x in loose if xx[x] < 4}
                if seeds - loose:
                    continue
                visible = {x for x in xx if any(le(v, x) for v in seeds)}
                if r not in options(states, loose, visible):
                    continue
                counts["final plans"] += 1
                if plan(states, loose, strong - weak - tiesY, mins, (frozenset(), tiesY)):
                    continue
                counts["two reports"] += 1
                if not two_reports(states, loose, visible, strong - weak - tiesY):
                    raise AssertionError((mins, states, loose, r, weak, visible))


def finish_unit(states, counts):
    xx = Counter(x for x, m in states)
    for loose in ordered_sets(set(xx), frozenset()):
        if any(
            le(four(x), four(y)) and y not in loose for x in loose if xx[x] < 4 for y in xx
        ):
            continue
        if not all(
            (x ^ {6, j} if j != 6 and len(x & {6, j}) == 1 else x) in loose
            for x in loose
            for j in mins
        ):
            continue
        if any(
            any((x, m) in states and m not in mins for m in T - x) and mins - x
            for x in set(xx) - loose
        ):
            continue
        red = {x for x in set(xx) - loose if mins - x}
        if any(
            le(y, x) and mins - y and y not in red and not T - y <= mins
            for x in red
            for y in xx
        ):
            continue
        if any(
            not symmetric(states, frozenset(range(a, b + 1)))
            for x in red
            for y in red
            if le(x, y)
            for a, b in zip(sorted(x), sorted(y))
            if a < b
        ):
            continue
        counts["choices"] += 1
        if plan_units(states, loose, red):
            continue
        visible = {
            x
            for x in xx
            if not (mins - x)
            or any((x, m) in states and m not in mins for m in T - x)
            or (x in loose and xx[x] < 4)
        }
        roots = options(states, loose, visible)
        if not roots:
            continue
        counts["shifted probes"] += 1
        allowed = options(
            frozenset(
                (x, m)
                for x, m in states
                if x in red or any(le(x, u) and (x - u) - mins and (u - x) <= mins for u in xx)
            ),
            loose,
            shifted=True,
        )
        roots = roots & allowed
        if not roots:
            continue
        raise AssertionError((mins, states, loose, visible, roots))


def plan_units(states, loose, red):
    rows = {}
    for x, m in states:
        y = T - x - {m}
        markers = frozenset(k for k in T - x if (x, k) in states)
        pairs = safe(x, m, x in loose, markers) | safe(y, m, False, frozenset())
        seen_set = {(mask(x), mask(x)), (mask(x | {m}), mask(x))}
        if x in red or T - x <= mins:
            seen_set.update((mask(x | {m}), mask(x - {i})) for i in x & mins)
        for seen in seen_set:
            rows[seen] = rows.get(seen, pairs) & pairs
    for first, possible in FIRST:
        by_answer = {}
        for seen, pairs in rows.items():
            key = seen[0] & first, seen[1] & first
            by_answer[key] = by_answer.get(key, possible) & pairs
            if not by_answer[key]:
                break
        else:
            return True
    return False


def ordered_sets(left, included):
    if not left:
        yield included
        return
    t = min(left, key=lambda x: sum(x))
    yield from ordered_sets(left - {t}, included)
    implied = {x for x in left if le(t, x)}
    yield from ordered_sets(left - implied, included | implied)


def main():
    p = ideals()
    counts = Counter()
    for h in {u - v for u in p for v in p if v < u}:
        counts["initial families"] += 1
        base, extra = groups(h)
        if plan(base.union(*extra)):
            continue
        counts["expanded families"] += 1

        for n in range(6, -1, -1):
            global mins
            mins = frozenset(range(n, 7))
            fixed = base.union(*(a for a in extra if any(m in mins for x, m in a)))
            swapped = frozenset(
                ((x ^ {6, j} if j != 6 and j in x else x), j) for x, m in base for j in mins
            )
            if not swapped <= fixed:
                break
            if not options(fixed, {x for x, m in fixed}, init=True):
                continue
            for choice in subsets([a for a in extra if not a <= fixed]):
                counts["patterns"] += 1
                states = fixed.union(*choice)
                if not symmetric(states, mins):
                    continue
                if not order_check(states):
                    continue
                counts["order-compatible patterns"] += 1
                if (
                    plan(states)
                    or (
                        unit
                        and plan(
                            states,
                            frozenset(),
                            frozenset(),
                            mins,
                            ({x for x, m in states}, frozenset()),
                        )
                    )
                    or not options(states, {x for x, m in states})
                ):
                    continue
                counts["residual"] += 1
                (finish_unit if unit else finish)(states, counts)
    print("unit" if unit else "general", dict(counts))


if __name__ == "__main__":
    for unit in (False, True):
        main()
    print("exceptions 0")
