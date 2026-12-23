"""Synthetic transcript profiles on bounded integer slices, standard Python only.

The recursion does not assume that a best strategy exists for all k at
once. It tries every distinct possible first capacity and checks that one
attainable profile is below every alternative at every partial sum.
"""
import argparse
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb

stats = Counter()


def profile(counts):
    """Descending (class size, multiplicity), omitting zeros."""
    return tuple(sorted(((v, n) for v, n in counts.items() if n and v), reverse=True))


def below(a, b):
    """Check all partial sums by merging the breakpoints of two linear curves."""
    assert sum(v*n for v, n in a) == sum(v*n for v, n in b)
    i = j = x = y = delta = 0
    while i < len(a) and j < len(b):
        if not x:
            av, x = a[i]
        if not y:
            bv, y = b[j]
        take = min(x, y)
        delta += take*(av-bv)
        if delta > 0:
            return False
        x -= take
        y -= take
        i += x == 0
        j += y == 0
    # Once the upper curve has reached the total no inequality can fail.
    return j == len(b)


@cache
def count(c, r):
    if r < 0 or r > sum(c):
        return 0
    if not c:
        return 1
    return sum(count(c[1:], r-v) for v in range(min(c[0], r)+1))


def fixed(asked, rest, r):
    """Direct coefficients for the numbers of possible answers and completions."""
    ans = Counter()
    for t in range(r+1):
        a, b = count(asked, t), count(rest, r-t)
        if a and b:
            ans[b] += a
    return profile(ans)


def mixed(c, r, target):
    # The target is the unique capacity of the decisive position if still hidden.
    return target in c and max(0, r-(sum(c)-target)) < target <= r


@cache
def optimum(c, r, d, target=0):
    """Induction over arbitrary adaptive trees, with optional classification."""
    assert c == tuple(sorted(c, reverse=True)) and 0 <= r <= sum(c)
    size = count(c, r)
    unresolved = target and mixed(c, r, target)
    if not d or not c:
        return None if unresolved else ((size, 1),)
    # One unknown coordinate follows from the total.
    if d >= len(c)-1:
        return ((1, size),)
    alternatives = [] if unresolved else [((size, 1),)]
    for i, cap in enumerate(c):
        if i and c[i-1] == cap:
            continue
        tail = c[:i]+c[i+1:]
        merged = Counter()
        stats['roots'] += 1
        for v in range(max(0, r-sum(tail)), min(cap, r)+1):
            child = optimum(tail, r-v, d-1, target if unresolved and cap != target else 0)
            if child is None:
                break
            merged.update(dict(child))
        else:
            alternatives.append(profile(merged))
    if not alternatives:
        return None
    # Any simultaneous optimum must be lexicographically first. Verify it.
    choice = min(alternatives)
    assert sum(v*n for v, n in choice) == size
    for other in alternatives:
        assert below(choice, other), (c, r, d, target, choice, other)
        stats['comparisons'] += 1
    return choice


def literal(c, r, d, require):
    """Small independent check using all rows and all distinct leaf-size vectors."""
    rows = tuple(x for x in product(*(range(v+1) for v in c)) if sum(x) == r)

    @cache
    def visit(group, remaining, depth):
        values = set()
        if not require or len({x[c.index(2)] == 2 for x in group}) <= 1:
            values.add((len(group),))
        if not depth:
            return values
        for i in remaining:
            children = defaultdict(list)
            for x in group:
                children[x[i]].append(x)
            next_cols = tuple(j for j in remaining if j != i)
            sizes = [visit(tuple(g), next_cols, depth-1) for g in children.values()]
            for selected in product(*sizes):
                values.add(tuple(sorted(sum(selected, ()), reverse=True)))
        return values

    all_profiles = visit(rows, tuple(range(len(c))), d)
    result = optimum(c, r, d, 2 if require else 0)
    assert bool(all_profiles) == (result is not None)
    if result:
        best = tuple(v for v, n in result for _ in range(n))
        assert best in all_profiles
        for other in all_profiles:
            # No use of the compressed comparison routine in this test.
            x = y = 0
            for i in range(max(len(best), len(other))):
                x += best[i] if i < len(best) else 0
                y += other[i] if i < len(other) else 0
                assert x <= y
            assert x == y == len(rows)
    stats['literal_cases'] += 1
    stats['literal_profiles'] += len(all_profiles)
    visit.cache_clear()


def check_one(c, r):
    stats['slices'] += 1
    stats['rows'] += count(c, r)
    for d in range(len(c)+1):
        best = optimum(c, r, d)
        assert best == fixed(c[:d], c[d:], r), (c, r, d)
        stats['budgets'] += 1
        stats['nonzero_k'] += sum(n for _, n in best)
        if len(c) <= 4 and (not c or c[0] <= 2):
            literal(c, r, d, False)


def family(p, units, direct):
    assert p >= 2 and units >= 3
    c = (5,)*p+(2,)+(1,)*units
    total = count(c, 3)
    if direct:
        # Distribute three indistinguishable units instead of iterating the box.
        passed = 0
        feasible = 0
        for tokens in combinations_with_replacement(range(len(c)), 3):
            x = tuple(tokens.count(i) for i in range(len(c)))
            if any(a > b for a, b in zip(x, c)):
                continue
            y = tuple(b-a for a, b in zip(x, c))
            ok = sum(sorted(x)[-2:]) >= 3 and sum(sorted(y)[-p:]) >= 5*p-1
            assert ok == (x[p] == 2)
            passed += ok
            feasible += 1
        assert (feasible, passed) == (total, p+units)
        stats['direct_rows'] += feasible
        stats['direct_pass'] += passed
    assert optimum(c, 3, 0, 2) is None
    for d in range(1, p+1):
        unconstrained = optimum(c, 3, d)
        decision = optimum(c, 3, d, 2)
        assert unconstrained == fixed(c[:d], c[d:], 3)
        assert decision == fixed((5,)*(d-1)+(2,), (5,)*(p-d+1)+(1,)*units, 3)
        # Formula independent of both recursive routines above.
        n = p-d+units+1
        largest = comb(n+2, 3)-units*n-1
        middle = comb(n+1, 2)-units
        assert largest >= middle > n
        bins = Counter()
        for size, mult in [(largest, 1), (middle, d), (n, comb(d+1, 2)), (1, comb(d+2, 3))]:
            bins[size] += mult
        assert unconstrained == profile(bins)
        assert sum(bins.values()) == comb(d+3, 3)
        bins[largest] -= 1
        bins[largest+1] += 1
        bins[1] -= 1
        assert decision == profile(bins)
        assert below(unconstrained, decision) and not below(decision, unconstrained)
        stats['forced_budgets'] += 1
        stats['strict_k'] += comb(d+3, 3)-1
        if p <= 3 and units == 3:
            literal(c, 3, d, True)
    assert optimum(c, 3, p+1, 2) == optimum(c, 3, p+1)


def wider(p, units, r):
    """Unequal high capacities. Unit counts below r test the limit of strictness."""
    high = tuple(range(2*r+p-2, 2*r-2, -1))
    tail = (1,)*units
    b = r-1
    c = high+(b,)+tail
    assert len(high) == p and min(high) == 2*r-1
    for d in range(1, p+1):
        best = optimum(c, r, d)
        forced = optimum(c, r, d, b)
        assert forced == fixed(high[:d-1]+(b,), high[d-1:]+tail, r)
        assert best == fixed(high[:d], c[d:], r)
        # Independently count weak compositions by choosing the unit positions.
        def ways(t):
            return sum(comb(units, a)*comb(p-d+t-a, t-a)
                       for a in range(min(t, units)+1)) - int(t == r)
        bins = Counter()
        for t in range(r+1):
            bins[ways(r-t)] += comb(d+t-1, t)
        assert profile(bins) == best and sum(bins.values()) == comb(r+d, d)
        bins[1] -= 1
        bins[ways(r)] -= 1
        bins[ways(r)+1] += 1
        assert profile(bins) == forced and below(best, forced)
        stats['unequal_budgets'] += 1
        if units >= r or d < p:
            assert ways(r) == best[0][0] and forced[0][0] == ways(r)+1
            stats['unequal_strict_k'] += comb(r+d, d)-1
            plateau = 0
        else:
            assert best[0][0] == forced[0][0]
            stats['tied_maxima'] += 1
            assert ways(r) == 2**units-1
            # Every residue t = units, ..., r-1 contributes 2**units rows.
            plateau = sum(comb(d+r-t-1, r-t) for t in range(units, r))
            assert best[0] == (2**units, plateau)
            assert forced[0] == (2**units, plateau+1)
            stats['plateau_ties'] += plateau
            stats['after_plateau'] += comb(d+r, d)-1-plateau
        # Literal reconstruction, independent of the breakpoint comparison.
        def expand(profile):
            return [v for v, m in profile for _ in range(m)]
        left, right = expand(best), expand(forced)
        assert len(left) == len(right)+1 == comb(d+r, d)
        delta = 0
        for k, (x, y) in enumerate(zip(left, right+[0]), 1):
            delta += y-x
            assert delta == int(plateau < k < len(left)), (c, r, d, k, delta)
            stats['all_k_checks'] += 1
    assert optimum(c, r, p+1, b) == optimum(c, r, p+1)


def main():
    if not __debug__:
        raise RuntimeError('Re-run without -O so the checks are active.')
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--full', action='store_true')
    args = ap.parse_args()
    limits = [0, 5, 5, 5, 5, 5, 5, 4, 3, 3] if args.full else [0, 4, 4, 4, 4, 4]
    for n, cap in enumerate(limits):
        for vals in combinations_with_replacement(range(cap+1), n):
            c = vals[::-1]
            for r in range(sum(c)+1):
                check_one(c, r)
    print('box grid', dict(stats), flush=True)
    for c, r in [((9, 5, 4, 2, 1), 10), ((9, 7, 7, 6, 3, 2, 2, 1), 13)] + [
            ((15+z, 8, 6, 4, 2, 2, 1, 1), 17) for z in range(3)]:
        check_one(c, r)
    print('with five controls', dict(stats), flush=True)
    optimum.cache_clear()
    count.cache_clear()
    for units in ([3, 4, 7, 13] if args.full else [3, 4]):
        for p in range(2, 65 if args.full else 11):
            family(p, units, p <= 16)
        optimum.cache_clear()
        count.cache_clear()
    print('including constrained profiles', dict(stats), flush=True)
    for r in range(4, 10 if args.full else 6):
        for units in (2, r-1, r, r+1):
            for p in range(2, 9 if args.full else 5):
                wider(p, units, r)
                optimum.cache_clear()
                count.cache_clear()
    print('including unequal capacities', dict(stats), flush=True)
    print('PASS')


if __name__ == '__main__':
    main()
