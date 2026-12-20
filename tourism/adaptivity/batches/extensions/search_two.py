"""Test B2<=D+1 on all selected small orderings. Standard library only.

Run python -B search_two.py 6 5, for example. The arguments are the number of
columns and the largest capacity allowed. This is a finite search only.
"""

from collections import Counter
from itertools import combinations, combinations_with_replacement
import sys

from check_rank_three import rows, tight


def try_batches(c, R, U, V, budget):
    """First batch attaining the budget, or None if none exists.

    For every directed transfer from the minority label to the other,
    record the changed pair and the minority endpoint. On any branch,
    the changed pairs among hidden columns are exactly those admitting
    such a recorded endpoint consistent with the first replies.
    """
    n = len(c)
    yes, no = set(), set()
    for x in rows(c, R):
        ok = (sum(sorted(x)[-3:]) >= U and
              sum(sorted(q-v for q, v in zip(c, x))[-3:]) >= V)
        (yes if ok else no).add(x)
    assert yes and no
    minority, other = (yes, no) if len(yes) < len(no) else (no, yes)
    edges = []
    for x in minority:
        for i, value in enumerate(x):
            if value == 0:
                continue
            for j, cap in enumerate(c):
                if i == j or x[j] == cap:
                    continue
                z = list(x)
                z[i] -= 1
                z[j] += 1
                if tuple(z) in other:
                    edges.append((x, (1 << i) | (1 << j)))

    def good(first):
        hidden = [i for i in range(n) if i not in first]
        # Each candidate H of n-budget unasked columns must avoid all edges.
        # For a given changed pair, mark every H containing that pair.
        alternatives = [sum(1 << j for j in H)
                        for H in combinations(hidden, n-budget)]
        full = (1 << len(alternatives)) - 1
        hitting = {}
        for i, j in combinations(hidden, 2):
            pair = (1 << i) | (1 << j)
            hitting[pair] = sum(1 << t for t, H in enumerate(alternatives)
                                if H & pair == pair)
        blocked = {}
        for x, pair in edges:
            if pair not in hitting:
                continue
            reply = tuple(x[i] for i in first)
            mask = blocked.get(reply, 0) | hitting[pair]
            if mask == full:
                return False
            blocked[reply] = mask
        return True

    # A first list using the whole budget is covered by the empty first list.
    seen = set()
    for size in range(budget):
        for first in combinations(range(n), size):
            signature = tuple(c[i] for i in first)
            if signature in seen:
                continue
            seen.add(signature)
            if good(first):
                return first
    return None


def run(n, upper):
    assert n >= 6 and upper >= 1
    total = Counter()
    for c in combinations_with_replacement(range(upper, 0, -1), n):
        total["capacity_vectors"] += 1
        for p in range(5, n):
            for R, U, V, d in tight(c, p, loss=2, report_depth=True):
                total["settings"] += 1
                if d <= 2:
                    total["depth_at_most_two"] += 1
                    continue
                first = try_batches(c, R, U, V, d+1)
                if first is None:
                    print("Candidate gap >= 2", c, R, U, V, p, d, flush=True)
                    total["gap_two_or_more"] += 1
                elif first:
                    total["followup_used"] += 1
                else:
                    total["fixed_suffices"] += 1
    print(n, upper, dict(total))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Checks require assertions")
    run(*map(int, sys.argv[1:]))
