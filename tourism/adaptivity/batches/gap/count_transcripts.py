"""A second finite check of the two-gate family using reply counts.

No project imports or transfer lemma. Given a partial reply, count all its
completions using a bounded-sum polynomial, then count those that pass.
A query transcript is mixed iff the latter count is positive and smaller.
Python 3.10+, standard library. All inputs are synthetic.
SPDX-License-Identifier: MIT
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import product


def positives(c, r, u, v, *, first_rank=None):
    """Visit rows summing to u with at most first_rank positives (default r).

    This is just the first peak condition. Check the second peak directly.
    """
    a = [0] * len(c)

    def visit(i, mass, slots):
        if not mass:
            if sum(sorted(w - z for w, z in zip(c, a))[-r:]) >= v:
                yield tuple(a)
            return
        if mass > sum(c[i:i + slots]):
            return
        yield from visit(i + 1, mass, slots)
        lo = max(1, mass - sum(c[i + 1:i + slots]))
        for z in range(lo, min(mass, c[i]) + 1):
            a[i] = z
            yield from visit(i + 1, mass - z, slots - 1)
        a[i] = 0

    yield from visit(0, u, r if first_rank is None else first_rank)


def costs(c, r, u, v, *, first_rank=None):
    """Compute the three minimax costs and the prefix cost for sorted c."""
    assert tuple(sorted(c, reverse=True)) == c
    assert 1 <= r <= len(c) and (first_rank is None or 1 <= first_rank <= len(c))
    yes = tuple(positives(c, r, u, v, first_rank=first_rank))
    assert yes and len(set(yes)) == len(yes)
    sizes = tuple(Counter(c).values())
    offsets = tuple(sum(sizes[:j]) for j in range(len(sizes)))
    states = sorted(product(*(range(k + 1) for k in sizes)), key=sum)
    subsets = {s: tuple(i for k, start in zip(s, offsets)
                        for i in range(start, start + k)) for s in states}

    @cache
    def completions(hidden, balance):
        if not hidden:
            return int(balance == 0)
        return sum(completions(hidden[1:], balance - z)
                   for z in range(min(balance, hidden[0]) + 1))

    groups = {}
    mixed = {}
    columns = range(len(c))
    for state, asked in subsets.items():
        hidden = tuple(c[i] for i in columns if i not in asked)
        partitions = defaultdict(list)
        for j, x in enumerate(yes):
            partitions[tuple(x[i] for i in asked)].append(j)
        mask = 0
        groups[state] = []
        for reply, ids in partitions.items():
            count = completions(hidden, u - sum(reply))
            assert count >= len(ids)
            subset = sum(1 << j for j in ids)
            if count > len(ids):
                mask |= subset
            groups[state].append(subset)
        mixed[state] = mask

    @cache
    def adaptive(s, remaining):
        if not (mixed[s] & remaining):
            return 0
        best = len(c) - sum(s)
        for j, limit in enumerate(sizes):
            if s[j] == limit:
                continue
            next_state = s[:j] + (s[j] + 1,) + s[j + 1:]
            worst = 0
            for group in groups[next_state]:
                child = remaining & group
                if child:
                    worst = max(worst, adaptive(next_state, child))
                    if worst + 1 >= best:
                        break
            best = min(best, worst + 1)
        return best

    depth = adaptive(states[0], (1 << len(yes)) - 1)
    fixed = min(sum(s) for s in states if not mixed[s])
    prefix = min(sum(s) for s in states
                 if not mixed[s] and subsets[s] == tuple(range(sum(s))))
    two = fixed
    # A permutation of hidden equal capacities fixes the first replies.
    # It is enough to extend each counted first set by further counts.
    for first in states:
        if sum(first) >= two:
            break
        unresolved = list(groups[first])
        for final in states:
            if sum(final) >= two:
                break
            if any(a > b for a, b in zip(first, final)):
                continue
            unresolved = [group for group in unresolved if group & mixed[final]]
            if not unresolved:
                two = sum(final)
                break
    total = completions(c, u)
    adaptive.cache_clear()
    completions.cache_clear()
    return total, len(yes), depth, two, fixed, prefix


def check(r, q, t):
    n = r - 1
    c = (r + 3,) * (r - 2) + (r + 2,) * (r - 1) + (3, 3) + (2,) * q + (1,) * t
    u = r * r + r - 1
    result = costs(c, r, u, u + 1)
    print(r, q, t, *result, flush=True)
    total, yes, d, b, f, p = result
    assert yes == q * (r + 2) + t + n * n + 1
    assert d == q + r and b == d + min(n, t) and f == p == d + n


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Checks require assertions")
    print("r q t rows passing D B2 F P")
    for params in ((3, 2, 1), (3, 2, 2), (3, 4, 2), (3, 2, 5),
                   (4, 3, 1), (4, 3, 2), (4, 3, 3), (4, 4, 5),
                   (4, 4, 2), (4, 5, 1),
                   (5, 4, 1), (5, 4, 2), (5, 4, 3), (5, 4, 4)):
        check(*params)
