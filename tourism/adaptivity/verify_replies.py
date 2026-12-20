"""Replay online lower-bound strategies against all question orders on fixtures.

Run with Python 3.10+. For each prefix a separate full enumeration must still
contain both decisions. No completion proposed in the proof is taken on trust.
"""

from collections import Counter
from itertools import product
from math import perm


def require(condition, *context):
    if not condition:
        raise AssertionError(context)


def fixtures(h):
    """Yield c, z, recipient, donor, A, H or Y, and whether both rows fail."""
    m = 2 * h + 2
    a = tuple(range(h - 1))
    other = tuple(range(h - 1, 2 * h - 2))
    # Two failing rows with unequal recipient/donor capacities, then A = H.
    c = (5,) * (h - 1) + (4,) * (h - 1) + (4, 4, 4, 3)
    z = (3,) * (h - 1) + (1,) * (h - 1) + (2, 1, 1, 2)
    yield c, z, m - 1, m - 2, a, other, True
    yield (2,) * m, (1,) * m, m - 1, m - 2, a, a, True

    # Y initially contains the recipient. Replacing it preserves a tie.
    yield (2,) * m, (1,) * m, m - 2, m - 1, a, other + (m - 2,), False

    # For each route, try L containing a one and L consisting of zeros.
    # Larger m also exercises histories with more than two variable queries.
    for extra in (0, 1):
        size = m + extra
        i, j = size - 2, size - 1
        for positive in (0, 1):
            for route in ("donor in Y", "small", "large"):
                entries = (3,) * (h - 1) if route == "large" else (2,) * (h - 1)
                c = (3,) * len(a) + (2,) * (size - len(a) - 1) + (1,)
                z = entries + (0,) * (size - len(a) - 3) + (positive, 1, 1)
                y = other + ((j,) if route == "donor in Y" else (2 * h - 2,))
                yield c, z, i, j, a, y, False


def oracle(c, total, h, u, v):
    """Encode all feasible completions as masks indexed by disclosed values."""
    by_answer = [[0] * (cap + 1) for cap in c]
    labels = [0, 0]
    bit = 1
    for x in product(*(range(cap + 1) for cap in c)):
        if sum(x) != total:
            continue
        y = [cap - value for cap, value in zip(c, x)]
        decision = sum(sorted(x)[-h:]) > u and sum(sorted(y)[-h:]) > v
        labels[decision] |= bit
        for col, value in enumerate(x):
            by_answer[col][value] |= bit
        bit <<= 1
    return by_answer, labels


def replay(c, z, i, j, a, witness, both, counts):
    m, h = len(c), len(a) + 1
    e = set(range(m - 2))
    t, d = z[i], z[j]
    u = t + sum(z[k] for k in a)
    v = sum(c[k] - z[k] for k in witness) + (c[j] - d if both else -1)
    w = tuple(z[k] + (k == i) - (k == j) for k in range(m))
    require(tuple(sorted(c, reverse=True)) == c and {i, j} == {m - 2, m - 1})
    require(all(0 <= w[k] <= c[k] for k in range(m)))
    require(sum(sorted(z)[-h:]) <= u < sum(sorted(w)[-h:]))
    require((sum(sorted(c[k] - z[k] for k in range(m))[-h:]) <= v) == both)
    require(sum(sorted(c[k] - w[k] for k in range(m))[-h:]) > v)
    # The last pair flips the answer. The first m-2 columns cannot suffice,
    # while the first m-1 determine the full row. Thus P = m-1 here.
    if i in witness:
        replacement = min(e.difference(a, witness))
        witness = tuple(replacement if k == i else k for k in witness)
        require(sum(c[k] - z[k] for k in witness) > v)
        counts["witness replacements"] += 1
    free = e.difference(a, witness)
    values = sorted(z[k] for k in free)
    variable = free | {i, j}
    target = len(variable) - 1
    companion = None
    if both:
        route = "both"
    elif target >= (m - 1) - 2 * h + 2:
        route = "basic"
    else:
        target += 1
        companion = next((k for k in a if z[k] <= t + 1), None)
        route = "large" if companion is None else "small"
        if companion is not None:
            variable.add(companion)
    require(target >= (m - 1) - 2 * h + 2, route, c, z)

    def reply(history, column):
        # History contains past questions only. The adversary never sees
        # the identity or order of future questions.
        if column in history:
            return history[column]
        if column not in variable:
            return z[column]
        asked = variable.intersection(history)
        if both:
            return values[len(asked)]
        if route == "large" and len(asked) == target - 2:
            # Fix the final reply from a passing completion. The independent
            # oracle below must still find a failing completion.
            left = variable - asked
            recipient = min(left - {j})
            if column == recipient:
                return t + 1
            return d - 1 if j in left else max(0, values[-1] - 1)
        if column == j:
            return d if any(values) else d - 1
        rank = len(asked - {j})
        if companion is not None:
            if rank == 0:
                return z[companion]
            rank -= 1
        return values[rank]

    by_answer, (fail, passed) = oracle(c, sum(z), h, u, v)

    def visit(history, possible):
        require(possible & fail and possible & passed, route, c, z, history)
        counts["prefixes"] += 1
        if len(history) == target - 1:
            counts[route + " terminal orders"] += 1
            return 1
        leaves = 0
        for col in range(m):
            if col in history:
                require(reply(history, col) == history[col], history, col)
                continue
            value = reply(history, col)
            require(0 <= value <= c[col], history, col, value)
            leaves += visit({**history, col: value}, possible & by_answer[col][value])
        return leaves

    require(visit({}, fail | passed) == perm(m, target - 1))
    counts["fixtures"] += 1


if __name__ == "__main__":
    for rank in (2, 3):
        summary = Counter()
        for example in fixtures(rank):
            replay(*example, summary)
        print(f"h={rank}: {dict(summary)}")
