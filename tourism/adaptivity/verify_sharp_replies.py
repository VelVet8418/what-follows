"""Check targeted adversary branches of the sharp two-row bound, Python 3.10+.

Each terminal query order gets two explicit completions. Check legality,
opposite labels, agreement on every disclosed column, and the same reply for
each shared prefix across all future orders. The examples use P = m-1.
"""

from itertools import permutations


def require(ok, *context):
    if not ok:
        raise AssertionError(context)


def top(x, h):
    return sum(sorted(x)[-h:])


def move(x, source, destination):
    result = list(x)
    result[source] -= 1
    result[destination] += 1
    return tuple(result)


def positions(order, variable):
    """Queried first in query order, then unqueried in column order."""
    return tuple(k for k in order if k in variable) + tuple(sorted(set(variable) - set(order)))


class Example:
    def __init__(self, name, a, w, g, i, j, first_case=False):
        # Each block is a list of (x,y) column pairs.
        self.name = name
        self.x, self.y = zip(*(*a, *w, *g, i, j))
        self.c = tuple(x + y for x, y in zip(self.x, self.y))
        self.m = len(self.c)
        self.i, self.j = self.m - 2, self.m - 1
        self.a = tuple(range(len(a)))
        self.w = tuple(range(len(a), len(a) + len(w)))
        self.g = tuple(range(len(a) + len(w), self.i))
        self.hx = len(a) + 1
        self.hy = self.hx if first_case else len(w) + 1
        self.u = top(self.x, self.hx)
        self.v = top(self.y, self.hy) - int(first_case)
        self.pass_row = move(self.x, self.j, self.i)
        require(self.label(self.pass_row) and not self.label(self.x), name)
        require(min(self.c[:-2]) >= max(self.c[-2:]), name, self.c)
        # Sorting with suitable tie order puts i,j last. They give a missed
        # edge after m-2 queries. The last entry follows from the row total.
        self.depth = self.m - 1 - max(self.hx, self.hy)

    def complement(self, row):
        return tuple(c - x for c, x in zip(self.c, row))

    def label(self, x):
        require(len(x) == self.m and sum(x) == sum(self.x), self.name, x)
        require(all(0 <= value <= cap for value, cap in zip(x, self.c)), self.name, x)
        return top(x, self.hx) > self.u and top(self.complement(x), self.hy) > self.v

    def run(self, pair):
        replies = {}
        leaves = 0
        for order in permutations(range(self.m), self.depth - 1):
            negative, positive = pair(self, order)
            require(not self.label(negative) and self.label(positive),
                    self.name, order, negative, positive)
            for length, column in enumerate(order, 1):
                prefix = order[:length]
                old = replies.setdefault(prefix, negative[column])
                require(old == negative[column] == positive[column],
                        self.name, prefix, old, negative, positive)
            leaves += 1
        print(f"{self.name}: depth >= {self.depth}, orders={leaves}, prefixes={len(replies)+1}")
        return leaves, len(replies) + 1


def first_case(e, order):
    # The maximal second-row witness at the failing input must contain i.
    # At the passing input j replaces a different member, leaving i in place.
    i, j = e.i, e.j
    x, y = e.x, e.y
    y_after = e.complement(e.pass_row)
    require(top(y[:i] + y[i+1:], e.hy) <= e.v, e.name)
    require(top(y_after[:i] + y_after[i+1:], e.hy) <= e.v, e.name)
    require(top(y_after[:j], e.hy) <= e.v, e.name)
    slots = positions(order, e.w)
    if sum(x[k] for k in e.w) >= 2:
        # The three coordinates in W share a total of two.
        zero, low, high = slots
        row = list(x)
        row[zero], row[low], row[high] = 0, 1, 1
        if i not in order and j not in order:
            return row, move(row, j, i)
        return row, move(row, low, high)
    if i not in order and j not in order:
        return x, e.pass_row
    source = i if i not in order else next(k for k in e.a[1:] if k not in order)
    destination = next(k for k in e.w if k not in order and x[k] == 0)
    return move(e.pass_row, source, destination), e.pass_row


def enough_mass(e, order):
    variable = (*e.g, e.i, e.j)
    slots = positions(order, variable)
    r, d = sorted(slots[-2:], key=e.c.__getitem__)
    row = list(e.x)
    for k, old in zip(slots[:-2], e.g):
        row[k] = e.x[old]
    row[r], row[d] = e.x[e.i], e.x[e.j]
    if len(set(variable).intersection(order)) <= len(slots) - 2:
        return row, move(row, d, r)
    a = next(k for k in e.a if k not in order and e.y[k] > 0)
    w = next(k for k in e.w if k not in order and e.x[k] > 0)
    return row, move(row, w, a)


def little_mass(e, order):
    i, j = e.i, e.j
    sy = min(e.y[k] for k in (*e.w, j))
    if e.c[i] < sy and not e.g:
        a = next(k for k in e.a if k not in order)
        w = next(k for k in e.w if k not in order)
        return move(e.pass_row, a, w), e.pass_row
    tied = tuple(k for k in e.w if e.y[k] == sy)
    row = list(e.y)
    if e.c[i] < sy:
        # Change the two endpoint roles and keep i fixed.
        g = e.g[0]
        difference = e.c[g] - e.c[j]
        row[i] = e.c[i] - (e.x[g] - difference)
        variable = (*e.g, j, *tied)
        values = [sy] * len(tied) + [e.y[k] for k in e.g[1:]]
        donor = e.c[j] - e.x[i]
    else:
        variable = (*e.g, i, j, *tied)
        values = [sy] * len(tied) + [e.y[k] for k in e.g]
        donor = e.y[i]
    slots = positions(order, variable)
    require(len(values) + 2 == len(slots))
    for k, value in zip(slots, values):
        row[k] = value
    d, r = sorted(slots[-2:], key=e.c.__getitem__)
    row[d], row[r] = donor, e.y[j]
    passing = move(row, d, r)
    if len(set(variable).intersection(order)) <= len(slots) - 2:
        return e.complement(row), e.complement(passing)
    a = next(k for k in e.a if k not in order and e.y[k] < sy)
    w = next(k for k in e.w if k not in order and k not in tied)
    return e.complement(move(passing, w, a)), e.complement(passing)


def equal_capacities(e, order):
    variable = (*e.a, e.i, *e.g)
    slots = positions(order, variable)
    require(len({e.c[k] for k in variable}) == 1)
    if e.g:
        row = list(e.x)
        for k, value in zip(slots, sorted((e.x[k] for k in variable), reverse=True)):
            row[k] = value
        return row, move(row, slots[-2], slots[-1])
    row = list(e.pass_row)
    for k, value in zip(slots, sorted(e.pass_row[k] for k in variable)):
        row[k] = value
    w = next(k for k in e.w if k not in order)
    return move(row, slots[-1], w), row


def convert_to_first_case(e, order):
    # Concentrating the two positive y entries on the first companion
    # preserves the first-row peak and makes the second-row peak pass.
    row = move(e.x, e.a[0], e.a[1])
    require(top(row, e.hx) == e.u and top(e.complement(row), e.hy) > e.v)
    passing = move(row, e.j, e.i)
    variable = (*e.a[1:], e.i)
    if e.j not in order and not set(variable).intersection(order):
        return row, passing
    source = next(k for k in variable if k not in order)
    destination = next(k for k in e.w if k not in order)
    return move(passing, source, destination), passing


def examples():
    a = [(4, 1), (5, 0), (5, 0), (5, 0)]
    for remaining in (0, 1):
        w = [(1, 4), (remaining, 5 - remaining), (0, 5)]
        yield Example(f"Case I, mandatory recipient, W sum {1+remaining}",
                      a, w, [], (1, 4), (1, 1), True), first_case

    yield Example("Both exclusive parts have mass",
                  [(4, 0), (3, 1), (4, 1)], [(1, 3), (0, 4), (1, 4)],
                  [(2, 2), (1, 3)], (2, 1), (1, 3)), enough_mass
    yield Example("First row has the longer peak",
                  [(4, 0), (3, 1), (4, 1), (5, 0)], [(1, 3), (0, 4), (1, 4)],
                  [(1, 3)], (2, 1), (1, 3)), enough_mass
    yield Example("Tied companions fit",
                  [(4, 0), (4, 1), (4, 0)], [(1, 3), (0, 4), (2, 4)],
                  [(2, 2)], (2, 1), (1, 3)), little_mass
    yield Example("Small endpoint, no free column",
                  [(4, 0), (4, 0), (4, 1)], [(1, 3), (0, 5), (1, 4)],
                  [], (1, 1), (1, 3)), little_mass
    yield Example("Small endpoint, reassigned roles",
                  [(6, 0), (5, 1), (5, 0)], [(1, 4), (0, 5), (1, 5)],
                  [(2, 4), (1, 4)], (2, 1), (1, 4)), little_mass
    yield Example("Second row has the longer peak",
                  [(6, 0), (5, 1), (5, 0)], [(1, 4), (0, 5), (1, 5), (2, 5)],
                  [(2, 4)], (2, 1), (1, 4)), little_mass
    yield Example("Concentration into the first companion",
                  [(3, 1), (2, 1), (3, 0), (3, 0)],
                  [(1, 2), (1, 2), (0, 3), (0, 3)],
                  [], (2, 1), (1, 1)), convert_to_first_case
    for g in ([], [(2, 1)]):
        yield Example(f"Equal capacities, outside tie {bool(g)}",
                      [(2, 1), (2, 1), (3, 0), (3, 0)],
                      [(1, 2), (1, 2), (0, 3), (0, 3)],
                      g, (2, 1), (1, 1)), equal_capacities


if __name__ == "__main__":
    results = [example.run(rule) for example, rule in examples()]
    print("Total orders and prefixes:", tuple(map(sum, zip(*results))))
