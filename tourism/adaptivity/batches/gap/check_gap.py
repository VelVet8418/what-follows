"""Exact finite checks for the ten-column rank-three instance.

Enumerate every row from the box and total. For each passing row, keep the
pairs that admit a unit transfer to a failing row. These give lower bounds
on arbitrary trees and on any two lists. They are also sufficient because
rows with the same queried values are connected by transfers off that list.

Run with Python 3.10 or later, without any third-party packages.
"""

from functools import lru_cache
from itertools import combinations

CAPACITIES = (6, 6, 5, 5, 3, 2, 2, 1, 1, 1)
TOTAL = FIRST = 11
SECOND = 15
SIZE = len(CAPACITIES)
COLUMNS = tuple(range(SIZE))
ALL = (1 << SIZE) - 1


def positions(mask):
    return tuple(i for i in COLUMNS if (mask >> i) & 1)


def masks(columns, count):
    return (sum(1 << i for i in subset) for subset in combinations(columns, count))


def rows(prefix=(), remaining=TOTAL):
    i = len(prefix)
    if i == SIZE:
        if remaining == 0:
            yield prefix
        return
    lower = max(0, remaining - sum(CAPACITIES[i + 1:]))
    upper = min(remaining, CAPACITIES[i])
    for v in range(lower, upper + 1):
        yield from rows(prefix + (v,), remaining - v)


def passes(x):
    y = tuple(c - v for c, v in zip(CAPACITIES, x))
    return sum(sorted(x)[-3:]) >= FIRST and sum(sorted(y)[-3:]) >= SECOND


def table_of_successes():
    for j in range(5, SIZE):
        x = [0] * SIZE
        x[2], x[3], x[j] = 5, 5, 1
        yield tuple(x)
    for j in (5, 6):
        for i in (2, 3):
            x = [0] * SIZE
            x[2], x[3], x[i], x[j] = 5, 5, 4, 2
            yield tuple(x)
        for i in (0, 1):
            x = [0] * SIZE
            x[i], x[4], x[j] = 6, 3, 2
            yield tuple(x)


def strategy(x):
    asked = set()

    def ask(i):
        asked.add(i)
        return x[i]

    g = ask(4)
    if g:
        pair = sorted([ask(0), ask(1)])
        ordinary = sorted([ask(5), ask(6)])
        decision = g == 3 and pair == [0, 6] and ordinary == [0, 2]
    else:
        subtotal = ask(2) + ask(3)
        if subtotal == 10:
            decision = ask(0) + ask(1) == 0
        elif subtotal == 9:
            decision = max(ask(5), ask(6)) == 2
        else:
            decision = False
    return decision, len(asked)


def changing_pairs(x):
    pairs = set()
    for i in COLUMNS:
        if not x[i]:
            continue
        for j in COLUMNS:
            if i == j or x[j] == CAPACITIES[j]:
                continue
            z = list(x)
            z[i] -= 1
            z[j] += 1
            if not passes(z):
                pairs.add((1 << i) | (1 << j))
    return tuple(sorted(pairs))


def image(x, columns):
    return tuple(x[i] for i in columns)


def solve(passing):
    incidence = tuple(changing_pairs(x) for x in passing)

    @lru_cache(maxsize=None)
    def depth(hidden, active):
        branches = []
        for k in active:
            if any(pair & hidden == pair for pair in incidence[k]):
                branches.append(k)
        if not branches:
            return 0
        best = hidden.bit_count() - 1
        for i in positions(hidden):
            groups = {}
            for k in branches:
                groups.setdefault(passing[k][i], []).append(k)
            worst = 0
            for group in groups.values():
                worst = max(worst, 1 + depth(hidden ^ (1 << i), tuple(group)))
                if worst >= best:
                    break
            best = min(best, worst)
        return best

    sequential = depth(ALL, tuple(range(len(passing))))
    budget = 6
    checked = 0
    for size in range(budget + 1):
        for first in masks(COLUMNS, size):
            checked += 1
            groups = {}
            for k, x in enumerate(passing):
                answers = image(x, positions(first))
                for pair in incidence[k]:
                    if not first & pair:
                        groups.setdefault(answers, set()).add(pair)
            possible_final_hidden = tuple(masks(positions(ALL ^ first), SIZE - budget))
            # One common reply defeats every second list, even after padding
            # the total number of distinct queries to the entire budget.
            assert any(
                all(any(pair & h == pair for pair in pairs)
                    for h in possible_final_hidden)
                for pairs in groups.values()
            ), positions(first)
    fixed = sum(1 << i for i in range(7))
    assert all(pair & fixed for pairs in incidence for pair in pairs)
    print("Changing row and pair combinations", sum(map(len, incidence)))
    print("First lists excluded at budget six", checked)
    print("Sequential depth", sequential)
    print("Two batches and fixed list", budget + 1)
    assert sequential == 5
    assert checked == 848


def main():
    passing = []
    count = 0
    maximum = 0
    for x in rows():
        count += 1
        decision = passes(x)
        by_plan, questions = strategy(x)
        assert decision == by_plan, x
        maximum = max(maximum, questions)
        if decision:
            passing.append(x)
    print("Feasible rows", count)
    print("Passing rows", len(passing))
    print("Worst sequential plan cost", maximum)
    assert sorted(passing) == sorted(table_of_successes())
    assert len(passing) == 13 and maximum == 5
    solve(passing)


if __name__ == "__main__":
    main()
