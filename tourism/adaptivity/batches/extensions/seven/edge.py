# See EDGE.md. SPDX-License-Identifier: MIT
"""The equality case B=p+q in EDGE.md. Only standard-library imports."""

from collections import Counter
from majority import FIRST, S, mask, safe, ideals, probes


def expand(family, low, high, tied):
    out = []
    for x in family:
        out.append(
            (x, 6, 0, safe(x, 6, x in low, frozenset()) | safe(S - x, 6, x in high, frozenset()))
        )
        if x in high:
            continue
        for a, side in ((x, 1), (S - x, -1)):
            for m in a:
                if x in low and (side == -1 or m not in tied):
                    continue
                b = a - {m}
                if any(
                    ((b | {j}) if side == 1 else S - b - {j})
                    not in (family if side == 1 else family - high)
                    for j in S - a
                    if j > m
                ):
                    continue
                if side == -1 and any(
                    all(j <= k for j, k in zip(sorted(S - t), sorted(b))) for t in high
                ):
                    continue
                out.append((x, m, side, safe(b | {6}, m, False, frozenset())))
    return out


def compatible(c, d, i, low, high, side, tied):
    x, m, u, _ = c
    z, n, v, _ = d
    if x in low and i != m and (i not in tied or (z not in low and i != n)):
        return False
    if z in high and (i not in tied or (x not in high and i != m)):
        return False
    if i not in tied and side and not ((side == 1 and v == 1) or (side == -1 and u == -1)):
        return False
    if i not in (m, n):
        if not z & tied and all(j <= k for j, k in zip(sorted(z)[:2], sorted(x - {i}))):
            return False
        if not (S - x) & tied and all(
            j <= k for j, k in zip(sorted(S - x)[:2], sorted(S - z - {i}))
        ):
            return False
    return True


def plan(family, low, high, tied):
    states = expand(family, low, high, tied)
    for first, pairs in FIRST:

        def ok(side):
            rows = {}
            for c in states:
                if side and c[2] == -side:
                    continue
                key = mask(c[0]) & first
                rows.setdefault(key, []).append(c)
            for key, group in rows.items():
                common = pairs
                for c in group:
                    common &= c[-1]
                    if not common:
                        return False
                for i in S:
                    smaller = key - (1 << i)
                    if key >> i & 1 and smaller in rows:
                        common = pairs
                        for c in group:
                            for d in rows[smaller]:
                                if compatible(c, d, i, low, high, side, tied):
                                    common &= c[-1] & d[-1]
                                    if not common:
                                        return False
            return True

        if (ok(1) and ok(-1)) if first >> 6 else ok(0):
            return True
    return False


def main():
    order = ideals()
    counts = Counter()
    for family in {u - v for u in order for v in order if v < u}:
        counts["families"] += 1
        if not probes(family, family, family):
            continue
        counts["preliminary"] += 1
        for low in {family - u for u in order}:
            for high in {family & u for u in order}:
                if low & high or not probes(family, low, high):
                    continue
                counts["orientations"] += 1
                for start in range(5, -1, -1):
                    tied = frozenset(range(start, 6))
                    if any(
                        (x - {a}) | {b} not in group
                        for group in (family, low, high)
                        for x in group
                        for a in x & tied
                        for b in tied - x
                    ):
                        break
                    if any(
                        (x - {i}) | {m} not in family - low
                        for x in high
                        for m in tied - x
                        for i in x
                    ):
                        continue
                    if any(
                        (x - {m}) | {i} not in family - high
                        for x in low
                        for m in tied & x
                        for i in S - x
                    ):
                        continue
                    counts["plans"] += 1
                    if not plan(family, low, high, tied):
                        raise AssertionError((family, low, high, tied))
    print(dict(counts))
    print("exceptions 0")


if __name__ == "__main__":
    main()
