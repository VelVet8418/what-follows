"""Validate discrete.tex with Python 3.10+ and the standard library.

Run python check_discrete.py for examples plus the exhaustive check.
Run python check_discrete.py --quick for examples and a small smoke test.

Rows are (positive total, baseline top-h amount). Enumerating all sorted
column totals and all row types uses the symmetry between labeled columns.
Integer optima come from enumeration of tables. Divisible optima use the
paper's general single-duration cuts and exhaustive subsets, with no use of
the two-period sorting rule. All comparisons are exact.
"""

from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from itertools import accumulate, combinations, combinations_with_replacement


def require(test, context):
    if not test:
        raise AssertionError(context)


def top(row, h):
    return sum(sorted(row, reverse=True)[:h])


def greedy(c, rows, h, integer):
    """The two sorting rules, plus the one-period lower-bound case."""
    c = sorted(c, reverse=True)
    require(1 <= h < len(c) <= h+2, (c, h))
    require(sum(c) == sum(r for r, q in rows), (c, rows))
    require(sum(c[:h]) <= sum(q for r, q in rows), ("promise", c, rows))
    if len(c) == h+1:
        return 0, "zero"

    # Scale the divisible inequalities by 2*h to avoid floating point.
    scale = 1 if integer else 2*h
    tail, early = [], []
    for r, q in rows:
        d = r-q
        low = (d+1)//2 if integer else h*d
        high = min(scale*d, scale*q//h)
        require(0 <= low <= high, (h, r, q))
        tail.append(scale*d-high)
        early.append((scale*d, low))

    budget = scale*c[-1]
    excess = sum(tail) - budget
    if excess > 0:
        for removed, gain in enumerate(sorted(tail, reverse=True), 1):
            excess -= gain
            if excess <= 0:
                return removed, "tail"
        raise AssertionError(("tail", c, rows))

    amount, lower = map(sum, zip(*early))
    caps = [scale*sum(c[k:]) for k in range(1, h)]
    for removed, (d, low) in enumerate(sorted(early, reverse=True)+[(0, 0)]):
        if all(amount+(h-k)*lower <= cap for k, cap in enumerate(caps, 1)):
            return removed, "early" if removed else "zero"
        amount -= d
        lower -= low
    raise AssertionError(("early", c, rows))


@lru_cache(None)
def compositions(total, m):
    if m == 1:
        return ((total,),)
    return tuple((j,)+v for j in range(total+1)
                 for v in compositions(total-j, m-1))


def oracle(m, h):
    """All attainable sorted integer columns and the best cost for each."""
    @lru_cache(None)
    def dp(rows):
        if not rows:
            return {(0,)*m: 0}
        previous = dp(rows[:-1])
        r, q = rows[-1]
        result = {}
        for row in compositions(r, m):
            loss = int(top(row, h) > q)
            for old, cost in previous.items():
                # Permute the old table and this row together. Every next
                # row permutation appears in the composition enumeration.
                col = tuple(sorted((x+y for x, y in zip(old, row)),
                                   reverse=True))
                result[col] = min(result.get(col, len(rows)+1), cost+loss)
        return result
    return dp


def real_caps(rows, m, h):
    """Precompute the right sides for all subsets in cardinality order."""
    for removed in range(len(rows)+1):
        for chosen in combinations(range(len(rows)), removed):
            rhs = tuple(sum(h*r if i in chosen else min(h*r, k*q)
                            for i, (r, q) in enumerate(rows))
                        for k in range(h, m+1))
            yield removed, rhs


def real_opt(c, h, rhs):
    lhs = tuple(h*t for k, t in enumerate(accumulate(c), 1) if k >= h)
    return next(cost for cost, cap in rhs
                if all(x <= y for x, y in zip(lhs, cap)))


def check_examples():
    for h, base, c, table in (
        (2, (2, 2, 2, 1), (11, 8, 8, 8),
         ((3, 2, 1, 1), (2, 2, 2, 1), (2, 2, 1, 2),
          (2, 1, 2, 2), (2, 1, 2, 2))),
        (3, (2, 2, 2, 2, 1), (7, 5, 5, 5, 5),
         ((3, 2, 2, 1, 1), (2, 1, 2, 2, 2), (2, 2, 1, 2, 2))),
    ):
        n, m = len(table), len(c)
        r, q = sum(base), top(base, h)
        rows = ((r, q),)*n
        require(tuple(map(sum, zip(*table))) == c, "columns")
        require(all(sum(row) == r and min(row) > 0 for row in table), "rows")
        require(sum(top(row, h) > q for row in table) == 1, "witness")
        require(top(c, h) < n*q, "decline and strict proportional fit")
        best = max(max(row) for row in compositions(r, m) if top(row, h) <= q)
        require(n*best < c[0], "integer obstruction")
        require(greedy(c, rows, h, True) == (1, "early"), "integer optimum")
        require(greedy(c, rows, h, False) == (0, "zero"), "divisible optimum")

    # h=1 with a binding tail cut, a tight one-period floor, a zero
    # column, and a nontrivial decrease when m=h+1.
    for h, rows, c, expected in (
        (1, ((9, 3), (9, 7)), (9, 8, 1), (1, "tail")),
        (1, ((3, 2), (3, 2)), (4, 2), (0, "zero")),
        (2, ((3, 3), (2, 2)), (4, 1, 0, 0), (0, "zero")),
        (2, ((8, 7), (8, 7)), (7, 5, 4), (0, "zero")),
    ):
        for integer in (False, True):
            require(greedy(c, rows, h, integer) == expected, (h, rows, c))
        require(oracle(len(c), h)(rows)[c] == expected[0], "boundary")
    print("PASS  both strict-gap examples and boundary cases", flush=True)


def verify(m, h, rmax, nmin, nmax):
    dp = oracle(m, h)
    types = sorted({(r, top(row, h))
                    for r in range(1, rmax+1) for row in compositions(r, m)})
    count = Counter()
    for n in range(nmin, nmax+1):
        for rows in combinations_with_replacement(types, n):
            # Aligning each baseline row in sorted order attains this
            # maximum aggregate top-h amount for the given row types.
            old = sum(q for r, q in rows)
            rhs = tuple(real_caps(rows, m, h))
            for c, cost in dp(rows).items():
                new = sum(c[:h])
                if new > old:
                    continue
                integer, kind = greedy(c, rows, h, True)
                real, case = greedy(c, rows, h, False)
                require(integer == cost, (h, rows, c, cost, integer))
                require(real == real_opt(c, h, rhs) <= integer, (h, rows, c))
                require(case != "early", ("real early branch", h, rows, c))
                count[kind if new < old else "tie"] += 1
    dp.cache_clear()
    print((m, h, rmax, nmin, nmax), dict(count), flush=True)
    return count


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--quick", action="store_true", help="small checks only")
    quick = parser.parse_args().quick
    check_examples()
    if quick:
        verify(3, 2, 4, 2, 2)
        verify(5, 3, 4, 2, 3)
    else:
        one = Counter()
        for m in range(2, 6):
            one.update(verify(m, m-1, 5, 2, 3))
        require(one == Counter(zero=2252, tie=2899), one)
        print("PASS  m=h+1", dict(one), flush=True)
        two = Counter()
        for m, rmax, nmin, nmax in ((3, 7, 2, 4), (4, 6, 2, 4),
                                    (5, 5, 2, 4), (6, 5, 2, 3),
                                    (7, 4, 2, 3), (4, 3, 5, 5)):
            two.update(verify(m, m-2, rmax, nmin, nmax))
        require(two == Counter(zero=465897, tail=33833, early=36, tie=90960), two)
        print("PASS  m=h+2", dict(two), flush=True)
        print(f"PASS  {sum(one.values()) + sum(two.values()):,} parameter sets", flush=True)
