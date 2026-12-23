# See DYNAMIC.md. SPDX-License-Identifier: MIT
"""See DYNAMIC.md. First-row entries below the detection threshold."""

from collections import Counter
from functools import cache
from itertools import combinations
from majority import PAIRS, S, T, ideals, groups, probes, subsets, mask, safe, FIRST, le
from visible import four, symmetric


def root_choices(states, loose):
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
                return not hidden & x and (x in loose or all((x, j) in states for j in hidden))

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

    reduced = frozenset((x, m) for x, m in states if m == 6 or 6 in x)
    return frozenset(i for i in T if ask(reduced, T, i))


def plan(states, loose=frozenset(), special=frozenset(), ties=frozenset()):
    rows = {}
    for x, m in states:
        pairs = safe(x, m, x in loose, ties if x in special else frozenset())
        seen = mask(x)
        rows[seen] = rows.get(seen, pairs) & pairs
    for x, m in states:
        for i in x:
            a = x - {i}
            if (a | {m}, i) not in states:
                continue
            # Every smaller capacity still exceeds the missed first entry.
            if any(
                (a | {j}, k) not in states
                for j in T - a - {m, i}
                if j > max(i, m)
                for k in (m, i)
            ):
                continue
            pairs = mask(
                n for n, (j, k) in enumerate(PAIRS) if {j, k} <= a or {j, k} <= (T - x - {m})
            )
            rows[mask(a)] = rows.get(mask(a), pairs) & pairs
    # A sole high u forces every earlier index together with any pair
    # to reach U. Use only mandatory m=6 sources to preserve pruning.
    cand = set()
    for u in T:
        if any(
            ((x | {m}) - {i}, i) not in states
            for x, m in states
            if m == 6 and u in x | {m}
            for i in (x | {m}) - {u}
        ):
            break
        cand.add(u)
    for x, m in states:
        for u in x & cand:
            if not all(((x | {m}) - {i}, i) in states for i in x - {u}):
                continue
            pairs = safe(x, m, False, frozenset())
            rows[1 << u] = rows.get(1 << u, pairs) & pairs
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


ALL = set(map(frozenset, combinations(T, 3)))


def check(states, counts):
    multiplicity = Counter(x for x, m in states)
    # First-coordinate threshold is monotone in the triple.
    # Second-coordinate threshold is monotone in the opposite order on quadruples.
    if any(
        le(x | {m}, y | {j}) and (y, j) not in states
        for x, m in states
        for y in multiplicity
        for j in T - y
    ):
        return
    if any(
        le(x | {m}, four(y)) and any(le(y, z) for z in multiplicity)
        for y in ALL - set(multiplicity)
        for x, m in states
    ):
        return
    counts["order-compatible patterns"] += 1
    hard = {x for x in multiplicity if multiplicity[x] >= 2}
    for loose in subsets(multiplicity):
        if any(le(x, y) and y not in loose for x in loose for y in multiplicity):
            continue
        if any(
            le(four(x), four(y)) and y not in loose
            for x in loose
            if multiplicity[x] < 4
            for y in multiplicity
        ):
            continue
        counts["loose choices"] += 1
        if plan(states, loose):
            continue
        roots = root_choices(states, loose)
        if not roots:
            continue
        blocked = {r: frozenset(x for x in hard - loose if r in x) for r in roots}
        if not all(blocked.values()):
            raise AssertionError((states, loose, roots))
        for end in range(2, 7):
            for start in range(end - 2, -1, -1):
                ties = frozenset(range(start, end + 1))
                if not symmetric(states, ties):
                    break
                for special in set(blocked.values()):
                    if not all(len(ties - x) >= 3 for x in special):
                        continue
                    counts["tie checks"] += 1
                    if not plan(states, loose, special, ties):
                        raise AssertionError((states, loose, special, ties))


def main():
    order = ideals()
    families = {u - v for u in order for v in order if v < u}
    counts = Counter()
    counts["nonempty families"] = len(families)
    for family in families:
        if not probes(family, family, set()):
            continue
        counts["six-position probe"] += 1
        base, extra = groups(family)
        if plan(base.union(*extra)):
            continue
        counts["expanded families"] += 1
        for choice in subsets(extra):
            states = base.union(*choice)
            counts["patterns"] += 1
            if plan(states):
                continue
            roots = root_choices(states, {x for x, m in states})
            if not roots:
                continue
            counts["residual patterns"] += 1
            check(states, counts)
    print(dict(counts))
    print("exceptions 0")


if __name__ == "__main__":
    main()
