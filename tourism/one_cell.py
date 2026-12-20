"""Exact, offline certificates for a counterfactual masking exercise in Saarland.

Rows are nights by country of residence, never people. Months here are one-based.
No optimiser or network access is needed to validate the certificates.
"""
from itertools import combinations
from fractions import Fraction as F
import json

if __package__:
    from .series import read, top, aggregate, changes, scenario
else:
    from series import read, top, aggregate, changes, scenario


def require(fact, note):
    if not fact:
        raise ValueError(note)


def saar():
    db, _ = read()
    return tuple(tuple(db["DEC0", y, r] for r in ("TOTAL", "DOM", "FOR")) for y in (2024, 2025))


def modify(reference, shifts):
    """A signed change to FOR in each month. The opposite goes to DOM."""
    combined, dom, foreign = reference
    require(all(1 <= j <= 12 and type(v) is int for j, v in shifts.items()), "Invalid edit")
    require(sum(shifts.values()) == 0, "Annual totals changed")
    y = tuple(n + shifts.get(i+1, 0) for i, n in enumerate(foreign))
    x = tuple(n - shifts.get(i+1, 0) for i, n in enumerate(dom))
    require(min(*x, *y) >= 0 and aggregate([x, y]) == combined, "Infeasible edit")
    return combined, x, y


def safe(row, cap):
    return all(a+b <= cap for a, b in combinations(row, 2))


def audit():
    baseline, now = saar()
    for table in [baseline, now]:
        require(aggregate(table[1:]) == table[0], "Nonadditive source")
    national, dom, foreign = now
    ids = range(1, 13)
    caps = [int(top(b) * sum(a)) for b, a in zip(baseline[1:], now[1:])]
    u, v = caps

    def compatible(table, asked):
        # The model conditions on BOTH row totals and ALL column totals.
        return (tuple(map(sum, table)) == tuple(map(sum, now)) and
                aggregate(table[1:]) == national and
                all(table[2][j-1] == foreign[j-1] for j in asked))

    def rises(table):
        return (not safe(table[1], u), not safe(table[2], v))

    require(rises(now) == (True, True) and top(now[0]) < top(baseline[0]), "Reported directions")
    # One swap unit shifts one night in each of two groups, in opposite directions.
    def swap(t):
        return modify(now, {6: t, 7: -t})
    first = foreign[6] + foreign[7] - v
    last = u - dom[6] - dom[7]
    require(first == 11650 and last == 13019, "Unexpected cap thresholds")
    for t in (first, 12000, last):
        require(rises(swap(t)) == (False, False), "No-rise witness failed")
    require(rises(swap(first-1))[1] and rises(swap(last+1))[0], "Transition endpoint failed")
    # July + August gives the lower and upper bounds. Every pair sum is affine
    # in t, so checking both endpoints proves sufficiency throughout the interval.
    # Every table with no foreign rise must remove at least 'first' nights from
    # its July+August cells. swap(first) attains this lower bound on shifted mass.
    july_max = (u + 2*v - national[5] - national[7]) // 2
    require(july_max == 76189 and foreign[6] > july_max, "July cut")
    boundary = modify(now, {5: -7196, 6: 18846, 7: -518, 8: -11132})
    require(boundary[2][6] == july_max and not any(rises(boundary)), "Tight upper bound")
    # A second witness holds June fixed. The first witness fixes all months
    # outside June and July. Thus every other single-cell question can fail.
    june_fixed = modify(now, {1: 12000, 7: -20000, 8: 8000})
    for j in ids:
        if j != 7:
            table = june_fixed if j == 6 else swap(12000)
            require(compatible(table, [j]) and not any(rises(table)), f"Month {j} has a witness")

    # To certify BOTH rises we need three months. For each smaller or competing
    # query, choose a missing peak and an unobserved spare month.
    def alternative(asked):
        missing = min({6, 7, 8}.difference(asked))
        spare = min({1, 2, 3, 4}.difference(asked))
        amount = 8000 if missing == 6 else -12000
        return modify(now, {missing: amount, spare: -amount})
    other_sets = 0
    for length in range(4):
        for asked in combinations(ids, length):
            if asked == (6, 7, 8):
                require(dom[5]+dom[7] > u and foreign[6]+foreign[7] > v, "Both forced")
            else:
                w = alternative(asked)
                require(compatible(w, asked) and not all(rises(w)), f"Alternative for {asked}")
                other_sets += 1
    require(other_sets == 298, "All competing sets through size three")

    # Neither particular group is forced by July alone.
    one = modify(now, {6: 8000, 2: -8000})
    two = modify(now, {8: -12000, 1: 12000})
    require(rises(one) == (False, True) and rises(two) == (True, False), "Identity")
    require(compatible(one, [7]) and compatible(two, [7]), "Hold July fixed")
    return {"geo": "DEC0", "residence_order": ["TOTAL", "DOM", "FOR"],
            "published_2024": baseline, "published_2025": now,
            "top2_caps_2025": caps, "first_swap_both_below": first,
            "last_swap_both_below": last, "max_july_for_if_neither_rises": july_max,
            "observed_july_for": foreign[6], "single_month_forces_at_least_one": [7],
            "minimum_months_forcing_both": [6, 7, 8], "other_subsets_checked": other_sets,
            "hypothetical_2025": {"swap_12000": swap(12000), "june_fixed": june_fixed,
                                   "july_boundary": boundary, "july_dom_only": two,
                                   "july_for_only": one}, "sensitivity": scenario([baseline, now], 2024, 2025)}


if __name__ == "__main__":
    print(json.dumps(audit(), indent=2))
