"""Finite checks of the proposed NMTS reduction on synthetic inputs.

Python 3.10+. Run python -B checks/verify_reduction.py from fairness/.
The batch comparison with all eligible labelled groupings at m=2n uses
Theorem 1. For three inputs, also test all 729 words by enumerating
admissible observer rankings. This script uses zero-based labels.
"""
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product
if __package__:
    from .heterogeneous import raw_checker
else:
    from heterogeneous import raw_checker


def reduction(x, y, z):
    """Encode a balanced indexed instance of size >= 2 after preprocessing."""
    x, y, z = tuple(x), tuple(y), tuple(z)
    r = len(x)
    if (r < 2 or r != len(y) or r != len(z)
            or any(type(t) is not int or t < 1 for t in x+y+z)):
        raise ValueError("Expected equally long positive integer lists of size >=2")
    if sum(x)+sum(y) != sum(z):
        raise ValueError("Use a fixed NO-instance if the sums differ")
    L = 1 + max(x+y+z)
    D = 4*r
    def block(values, base):
        order = sorted(range(r), key=lambda h: (-values[h], h))
        return tuple((base+values[j])*D + (r-pos)
                     for pos, j in enumerate(order)), order
    early, ex = block(x,6*L)
    late, ey = block(y,L)
    common = early + late + (D,)
    tops = tuple((7*L+t)*D for t in z) + (10*L*D,)
    rows = tuple((t,)+common for t in tops)
    for a in rows:
        if not (a[1]+a[2]>a[0] and all(p>q for p,q in zip(a,a[1:]+(0,)))):
            raise AssertionError(a)
    return rows, ex, ey


def numeric_matchings(x,y,z,ex,ey):
    """Convert each solution of the integer equations to its labelled word."""
    r = len(x)
    result = set()
    for px in permutations(range(r)):
        for py in permutations(range(r)):
            if all(x[px[i]] + y[py[i]] == z[i] for i in range(r)):
                result.add((r,) + tuple(px.index(j) for j in ex)
                           + tuple(py.index(j) for j in ey) + (r,))
    return result


@lru_cache(None)
def pair_partitions(available):
    if not available:
        return [()]
    x, *rest = available
    return [((x,y),) + pairs for j,y in enumerate(rest)
            for pairs in pair_partitions(tuple(rest[:j]+rest[j+1:]))]


def every_labelled_grouping(rows):
    """No pruning by the claimed early/late structure or special label."""
    n = len(rows)
    answer = set()
    for pairs in pair_partitions(tuple(range(2*n))):
        candidates = [tuple(i for i,a in enumerate(rows) if p == 0 or a[p]+a[q] >= a[0])
                      for p,q in pairs]
        for labels in product(*candidates):
            if len(set(labels)) == n:
                w = [None]*(2*n)
                for (p,q), label in zip(pairs,labels):
                    w[p] = w[q] = label
                answer.add(tuple(w))
    return answer


def compare(x,y,z,raw=False):
    rows,ex,ey = reduction(x,y,z)
    by_numbers = numeric_matchings(x,y,z,ex,ey)
    by_positions = every_labelled_grouping(rows)
    if by_numbers != by_positions:
        raise AssertionError((x,y,z,by_numbers,by_positions))
    if raw:
        n = len(rows)
        direct = raw_checker(2*n)
        by_ranking = {w for w in product(range(n),repeat=2*n) if direct(w, rows)}
        if by_numbers != by_ranking:
            raise AssertionError((x,y,z,by_numbers,by_ranking))
        print("Raw EFX check",x,y,z,"words",n**(2*n),"accepted",len(by_ranking))
    return bool(by_numbers)


if __name__ == "__main__":
    compare((1,3),(1,3),(2,6),raw=True)
    compare((1,3),(1,3),(3,5),raw=True)
    compare((1,1),(1,1),(2,2),raw=True)
    for r in (2,3):
        count = accepted = 0
        xy = list(combinations_with_replacement(range(1,5),r))
        targets = list(combinations_with_replacement(range(1,9),r))
        for x,y in product(xy, repeat=2):
            for z in targets:
                if sum(x)+sum(y) == sum(z):
                    count += 1
                    accepted += int(compare(x,y,z))
        print("r",r,"balanced instances",count,"YES",accepted,
              "NO",count-accepted,"differences",0)
