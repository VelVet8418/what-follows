"""A finite implication for arbitrary seven capacities. See MAJORITY.md.
Uses only the Python standard library and check_small_slack.py.
"""

from collections import Counter
from functools import cache
from itertools import combinations
from check_small_slack import S, ideals, probes

T = S | {6}
PAIRS = tuple(combinations(range(7), 2))


def subsets(items):
    for n in range(len(items) + 1):
        for part in combinations(items, n):
            yield frozenset(part)


def movable(family):
    # A replacement of m by h retains the other two slots a.
    # Every smaller capacity replacing h instead of m must also work.
    return {
        t - {m}
        for t in family
        for m in t
        if all((t - {m}) | {j} in family for j in S - t if j > m)
    }


def groups(family):
    base = frozenset((t, 6) for t in family)
    extra = []
    for a in movable(family):
        extra.append(frozenset((a | {6}, m) for m in S - a if a | {m} in family))
    for a in movable({S - t for t in family}):
        extra.append(frozenset((S - a - {m}, m) for m in S - a if S - a - {m} in family))
    return base, extra


def root_choices(states):
    # Return every first question surviving the three-colour probe.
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
                    return all(((x | {m}) - {j}, j) in states for j in hidden)
                return not hidden & x and all((x, j) in states for j in hidden)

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


def mask(indices):
    return sum(1 << i for i in indices)


FIRST = [
    (mask(a), mask(i for i, (u, v) in enumerate(PAIRS) if u not in a and v not in a))
    for n in range(5)
    for a in combinations(range(7), n)
]


@cache
def safe(x, m, loose, ties):
    return mask(
        i
        for i, (u, v) in enumerate(PAIRS)
        if (u in x) == (v in x) and (m not in (u, v) or loose or (u in ties and v in ties))
    )


def plan(
    states,
    lx=frozenset(),
    ly=frozenset(),
    ties=frozenset(),
    special=(frozenset(), frozenset()),
):
    rows = {}
    for x, m in states:
        y = T - x - {m}
        pairs = safe(x, m, x in lx, ties if x in special[0] else frozenset())
        pairs |= safe(y, m, y in ly, ties if y in special[1] else frozenset())
        for seen in (mask(x), mask(x | {m})):
            rows[seen] = rows.get(seen, pairs) & pairs
    for first, possible in FIRST:
        by_answer = {}
        for seen, pairs in rows.items():
            key = seen & first
            by_answer[key] = by_answer.get(key, possible) & pairs
            if not by_answer[key]:
                break
        else:
            return True
    return False


def symmetric(states, ties):
    for x, m in states:
        for j in ties - {6}:
            y = x ^ {j, 6} if (j in x) != (6 in x) else x
            n = j if m == 6 else 6 if m == j else m
            if (y, n) not in states:
                return False
    return True


TRIPLES = tuple(map(frozenset, combinations(range(7), 3)))
QUADS = tuple(T - x for x in TRIPLES)


def le(a, b):
    return all(i <= j for i, j in zip(sorted(a), sorted(b)))


# A pair of witnessed inequalities implies all partitions satisfying both
# coordinatewise comparisons. Capacities in the same size class are decreasing.
UP = {x: mask(i for i, y in enumerate(TRIPLES) if le(y, x)) for x in TRIPLES}
DOWN = {x: mask(i for i, y in enumerate(QUADS) if le(x, y)) for x in QUADS}
SETS = {x: mask(i for i, y in enumerate(QUADS) if x <= y) for x in TRIPLES}


def order_check(states):
    up = down = 0
    for x, m in states:
        up |= UP[x]
        down |= DOWN[x | {m}]
    actual = 0
    for i, x in enumerate(TRIPLES):
        if up >> i & 1:
            actual += (down & SETS[x]).bit_count()
    return actual == len(states)


def required(states, freq, r):
    return {
        x
        for x, n in freq.items()
        if n >= 2
        and r in x
        and any(
            ((x - {i}) | {m}, i) not in states
            for i in x - {r}
            for m in T - x
            if (x, m) in states
        )
    }


def root_check(states, roots, counts):
    reverse = frozenset((T - x - {m}, m) for x, m in states)
    xx = Counter(x for x, m in states)
    yy = Counter(y for y, m in reverse)
    for r in roots:
        counts["root checks"] += 1
        a = required(states, xx, r)
        b = required(reverse, yy, r)
        for i in range(6, -1, -1):
            ties = frozenset(range(i, 7))
            if not symmetric(states, ties):
                break
            sx = {x for x in a if len(ties - x) >= 3}
            sy = {y for y in b if len(ties - y) >= 3}
            if any(xx[x] < 4 for x in a - sx) or any(yy[y] < 4 for y in b - sy):
                continue
            counts["additional plans"] += 1
            if not plan(states, a - sx, b - sy, ties, (sx, sy)):
                raise AssertionError((states, r, ties))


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
            if plan(states):
                continue
            roots = root_choices(states)
            if not roots:
                continue
            counts["residual"] += 1
            root_check(states, roots, counts)
    print(dict(counts))
    print("exceptions 0")


if __name__ == "__main__":
    main()
