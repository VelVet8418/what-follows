"""Direct minimax check of one five-column example for rank three."""

from itertools import combinations, product


c = (4, 3, 3, 2, 1)
R, U, V = 4, 4, 8
columns = frozenset(range(len(c)))


def peak(x):
    return sum(sorted(x)[-3:])


def decision(x):
    return peak(x) >= U and peak(a - b for a, b in zip(c, x)) >= V


def replies(rows, chosen):
    groups = {}
    for x in rows:
        groups.setdefault(tuple(x[i] for i in chosen), []).append(x)
    return groups.values()


def plans(available):
    for n in range(len(available) + 1):
        yield from combinations(sorted(available), n)


def constant(rows):
    return len({decision(x) for x in rows}) == 1


def fixed(rows, available):
    return next(len(s) for s in plans(available)
                if all(constant(group) for group in replies(rows, s)))


def ask(rows, available, s, continuation):
    return len(s) + max(continuation(group, available.difference(s))
                        for group in replies(rows, s))


def adaptive(rows, available):
    if constant(rows):
        return 0
    return min(ask(rows, available, [i], adaptive) for i in available)


if __name__ == "__main__":
    X = [x for x in product(*(range(a + 1) for a in c)) if sum(x) == R]
    sequential = [ask(X, columns, [i], adaptive) for i in sorted(columns)]
    by_first_list = [ask(X, columns, s, fixed) for s in plans(columns)]
    print("feasible, passing", len(X), sum(map(decision, X)))
    print("sequential costs by first column", sequential)
    print("two-batch costs by first list, sorted by length then lexicographically")
    print(by_first_list)
    costs = adaptive(X, columns), min(by_first_list), fixed(X, columns)
    print("D, B2, F", costs)
    assert costs == (3, 4, 4)
