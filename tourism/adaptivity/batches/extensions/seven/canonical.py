"""See CANONICAL.md. Standalone with check_small_slack.py."""

from collections import Counter
from itertools import combinations
from check_small_slack import S, ideals, probes


def simple(family):
    # With at most three ordinary queries, ask h in the first batch.
    for n in range(4):
        for a in combinations(S, n):
            asked = frozenset(a)
            free = S - asked
            for answer in {t & asked for t in family}:
                group = [t for t in family if t & asked == answer]
                if not any(
                    all((i in t) == (j in t) for t in group) for i, j in combinations(free, 2)
                ):
                    break
            else:
                return True
    return False


def plan(family, low, high, order):
    def compatible(x, y, i):
        if x in low or y in high:
            return False
        if order and all(j <= k for j, k in zip(sorted(y)[:2], sorted(x - {i}))):
            return False
        return True

    for n in range(5):
        for a in combinations(S, n):
            asked = frozenset(a)
            free = S - asked

            def done(group):
                if any(
                    all((i in t) == (j in t) for t in group) for i, j in combinations(free, 2)
                ):
                    return True
                return any(
                    all((j not in t and t in low) or (j in t and t in high) for t in group)
                    for j in free
                )

            groups = {}
            for t in family:
                groups.setdefault(t & asked, set()).add(t)
            for seen, left in groups.items():
                if not done(left):
                    break
                for i in seen:
                    right = groups.get(seen - {i}, set())
                    possible = set()
                    for x in left:
                        for y in right:
                            if compatible(x, y, i):
                                possible.update((x, y))
                    if not done(possible):
                        break
                else:
                    continue
                break
            else:
                return True
    return False


def main():
    p = ideals()
    counts = Counter()
    for h in {u - v for u in p for v in p if v < u}:
        if not probes(h, h, h):
            continue
        counts["preliminary"] += 1
        if simple(h):
            continue
        counts["need orientations"] += 1
        for low in {h - u for u in p}:
            for high in {h & u for u in p}:
                if low & high or not probes(h, low, high):
                    continue
                counts["surviving orientations"] += 1
                if plan(h, low, high, False):
                    continue
                counts["order needed"] += 1
                if not plan(h, low, high, True):
                    raise AssertionError((h, low, high))
    print(dict(counts))
    print("exceptions 0")


if __name__ == "__main__":
    main()
