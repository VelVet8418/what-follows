"""Permutation symmetry for a tied block, and the least extra capacity."""

from majority import T


def symmetric(states, ties):
    k = max(ties)
    for x, m in states:
        for j in ties - {k}:
            y = x ^ {j, k} if (j in x) != (k in x) else x
            n = j if m == k else k if m == j else m
            if (y, n) not in states:
                return False
    return True


def four(x):
    return x | {max(T - x)}
