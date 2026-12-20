"""Direct checks for the short-prefix review. Standard library, Python 3.10+."""

from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, combinations_with_replacement
from pathlib import Path

DRAFT = "a637cb63dd1b31111c947c7f86cb4777cd065e7ab0f8a186064a6641981f7315"


def rows(c, total):
    if not c:
        if total == 0:
            yield ()
        return
    for x in range(max(0, total - sum(c[1:])), min(total, c[0]) + 1):
        for tail in rows(c[1:], total - x):
            yield (x,) + tail


def top(x, h):
    return sum(sorted(x)[-h:])


def sub(c, x):
    return tuple(a - b for a, b in zip(c, x))


def mass(x, positions):
    return sum(x[j] for j in positions)


def partition(data):
    bins = [{} for _ in data[0]]
    for i, x in enumerate(data):
        for j, v in enumerate(x):
            bins[j][v] = bins[j].get(v, 0) | (1 << i)
    return tuple(tuple(q.values()) for q in bins)


def tree_test(bins, all_rows, yes, limit):
    no = all_rows ^ yes

    @lru_cache(None)
    def can(group, depth):
        if not group & yes or not group & no:
            return True
        if depth == 0:
            return False
        for question in bins:
            parts = [b & group for b in question if b & group]
            if len(parts) > 1 and all(can(p, depth - 1)
                                      for p in sorted(parts, key=int.bit_count, reverse=True)):
                return True
        return False

    at_limit = can(all_rows, limit)
    if at_limit:
        assert not can(all_rows, limit - 1)
    can.cache_clear()
    return at_limit


def changes(data):
    # Adjacent rows in lexicographic order suffice to detect mixed prefixes.
    bins = Counter()
    for i, (x, z) in enumerate(zip(data, data[1:])):
        first = next(j for j in range(len(x)) if x[j] != z[j])
        bins[first + 1] |= 1 << i
    return sorted(bins.items(), reverse=True)


def labels(data, ranks):
    result = {}
    for h in ranks:
        peaks = [top(x, h) for x in data]
        masks = Counter()
        for i, v in enumerate(peaks):
            masks[v] |= 1 << i
        yes = 0
        result[h] = {}
        for u in range(max(peaks), min(peaks) - 1, -1):
            yes |= masks[u]
            result[h][u] = yes
    return result


def check_structure(c, data, dual, h, k, u, v, yes, d, counts):
    # Evaluate each orientation independently, testing the full characterization.
    for xrows, a, r, first, second in ((data, h, k, u, v), (dual, k, h, v, u)):
        total = sum(xrows[0])
        p = d + r
        y = set(range(r))
        o = set(range(r, p))
        tail = set(range(p, len(c)))
        if (a == d + 1 <= r and first == total and second == mass(c, y) - 1
                and all(c[j] == 1 for j in tail)
                and all(2 <= c[j] <= c[r - 1] - 2 for j in o)
                and mass(c, o) >= total - 1
                and all(mass(c, o - {j}) <= total - 3 for j in o)):
            break
    else:
        raise AssertionError((c, sum(data[0]), h, k, u, v, d))
    counts["classified"] += 1
    counts["classified_rows"] += len(data)
    if xrows is dual:
        counts["swapped"] += 1
    # Test both uniqueness statements from Sections 3 and 4.
    core = set(range(p))
    test1 = [set(s) for s in combinations(core, d)
             if mass(c, s) >= total - 1 and mass(c, core.difference(s)) >= second]
    test2 = [set(s) for s in combinations(o | tail, d) if mass(c, s) >= total - 1]
    assert test1 == test2 == [o]
    # Directly verify every transcript on O, then every changing transfer
    # across positions P and P+1, using zero-based indices p-1 and p.
    passing = {x for i, x in enumerate(xrows) if yes >> i & 1}
    assert passing == {x for x in xrows if mass(x, o) >= total - 1}
    moves = 0
    for x in xrows:
        if x in passing:
            continue
        for delta in (-1, 1):
            z = list(x)
            z[p - 1] += delta
            z[p] -= delta
            if tuple(z) not in passing:
                continue
            moves += 1
            assert delta == 1 and top(x, a) == first - 1
            assert top(sub(c, x), r) >= second
            assert x[p] == 1 and mass(z, o) == total - 1
            assert all(z[j] >= 2 for j in o)
    assert moves
    counts["moves"] += moves


def check(c, total, counts, targeted=None):
    data = tuple(rows(c, total))
    dual = tuple(sub(c, x) for x in data)
    adjacent = changes(data)
    ranks = range(2, len(c))
    first = labels(data, ranks)
    second = labels(dual, ranks)
    all_rows = (1 << len(data)) - 1
    bins = None
    cache = {}
    if targeted is None:
        settings = ((h, k, u, v) for h in ranks for k in ranks
                    for u in first[h] for v in second[k])
    else:
        settings = (targeted,)
    for h, k, u, v in settings:
        counts["settings"] += 1
        yes = first[h][u] & second[k][v]
        flips = yes ^ (yes >> 1)
        p = next((t for t, mask in adjacent if mask & flips), 0)
        if p >= h + k:
            continue
        counts["short"] += 1
        d = p - max(h, k)
        # A nonconstant decision has D >= 1. Only d >= 1 can be critical.
        if d < 1:
            continue
        counts["tested"] += 1
        if bins is None:
            bins = partition(data)
        if (yes, d) not in cache:
            cache[yes, d] = tree_test(bins, all_rows, yes, d)
        if cache[yes, d]:
            counts["critical"] += 1
            if d >= 2:
                check_structure(c, data, dual, h, k, u, v, yes, d, counts)


def main():
    if not __debug__:
        raise SystemExit("Run without -O")
    raw = Path(__file__).with_name("read.md").read_bytes().replace(b"\r\n", b"\n")
    assert sha256(raw).hexdigest() == DRAFT
    counts = Counter()
    for m in range(3, 8):
        for c in combinations_with_replacement(range(1, 6), m):
            if sum(c) <= 18:
                for total in range(1, sum(c) // 2 + 1):
                    check(c[::-1], total, counts)
    print("grid", dict(counts), flush=True)
    counts.clear()
    for head, middle, tail_size, total in (
        ((5, 5, 5), (3, 3), 3, 6),
        ((7, 6, 5, 5), (3, 2), 2, 6),
        ((4, 4, 4, 4), (2, 2, 2), 1, 7),
        ((6, 6, 6, 6, 6), (4, 3, 3), 2, 10),
        ((4, 4, 4, 4, 4), (2, 2, 2, 2), 1, 9),
    ):
        c = head + middle + (1,) * tail_size
        h, k, u, v = len(middle) + 1, len(head), total, sum(head) - 1
        check(c, total, counts, (h, k, u, v))
        check(c, sum(c) - total, counts, (k, h, v, u))
    assert counts["classified"] == 10
    print("selected", dict(counts), flush=True)


if __name__ == "__main__":
    main()
