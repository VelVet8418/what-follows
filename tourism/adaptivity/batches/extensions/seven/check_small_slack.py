"""Six-position order ideals and the relaxed preliminary tree probe."""

from functools import cache
from itertools import combinations

S = frozenset(range(6))
TRIPLES = list(combinations(range(6), 3))


def ideals():
    # Lexicographic order extends componentwise order.
    out = {frozenset()}
    for t in TRIPLES:
        below = {frozenset(r) for r in TRIPLES if r != t and all(x <= y for x, y in zip(r, t))}
        extra = {u | {frozenset(t)} for u in out if below <= u}
        out.update(extra)
    return out


def probes(family, low, high):
    @cache
    def search(active, free):
        if not active:
            return True
        # Can stop the six-column simulation by reading the small column.
        if len(free) == 3 and all(not (t & free) or free <= t for t in active):
            return True
        # Four large columns already read. The small column is hidden.
        if len(free) == 2:
            return all(
                (not (t & free) and t in low) or (free <= t and t in high) for t in active
            )
        for i in free:
            if all(
                search(frozenset(t for t in active if (i in t) == side), free - {i})
                for side in (False, True)
            ):
                return True
        return False

    return search(family, S)
