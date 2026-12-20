"""Check the low-capacity last-query lemma of MINIMUM_THREE.md on small slices.

Run python -B check_depth_two.py. The check needs no project imports.
"""

from itertools import product


def check(b, k, other_rank):
    p, C = max(k, other_rank), 5
    top = sum(sorted(b + (C,), reverse=True)[:p])
    rectangles = [[((1 << (i*top))-1) // ((1 << top)-1) * ((1 << j)-1)
                   for j in range(top+1)] for i in range(top+1)]
    count = 0
    for z in range(C+1):
        for j in range(p, len(b)):
            states = {}
            for x in product(*(range(h+1) for h in b)):
                y = tuple(c-v for c, v in zip(b, x))
                u = sum(sorted(x + (z,), reverse=True)[:k])
                v = sum(sorted(y + (C-z,), reverse=True)[:other_rank])
                bits = rectangles[u][v]
                group = states.setdefault(sum(x), {})
                lo, hi = group.get(x[j], (bits, bits))
                group[x[j]] = lo & bits, hi | bits
            for residual, group in states.items():
                # Exclude all cap pairs allowing both decisions at fixed x_j.
                mixed = 0
                for lo, hi in group.values():
                    mixed |= lo ^ hi
                for value, (lo, hi) in group.items():
                    if value-1 not in group:
                        continue
                    transition = lo & ~group[value-1][1] & ~mixed
                    if not transition:
                        continue
                    assert k == 3 and j == p and z > 0 and value >= 2
                    assert residual-value == 1 and C-z <= b[p-1]-2
                    U, V = residual+z, sum(b[:p])-1
                    assert transition == 1 << ((U-1)*top + V-1)
                    count += 1
    print(b, k, other_rank, count)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Checks require assertions")
    for b, k, other in [
            ((5, 4, 3, 2, 1), 3, 3),
            ((6, 5, 4, 2, 1), 3, 3),
            ((6, 5, 4, 2, 1, 1), 3, 3),
            ((7, 6, 5, 4, 2, 1), 3, 4),
            ((7, 6, 5, 4, 2, 1), 4, 3),
            ((7, 6, 5, 4, 2, 1), 4, 4)]:
        check(b, k, other)
