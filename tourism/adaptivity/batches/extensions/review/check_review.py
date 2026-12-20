"""Finite checks of Sections 4-6. Run with Python 3.10+ and assertions enabled."""
from collections import Counter
from itertools import permutations, product
from math import perm

if not __debug__:
    raise RuntimeError("These checks need assertions.")

counts = Counter()
cases = Counter()


def peak(row):
    return sum(sorted(row)[-3:])


def vote(c, u, v, x):
    return peak(x) >= u and peak([a - b for a, b in zip(c, x)]) >= v


def verify(name, c, total, u, v, depth, play):
    """Check each ordered transcript and compare its short prefixes to all others."""
    assert list(c) == sorted(c, reverse=True) and min(c) > 0
    cols = tuple(range(len(c)))
    by_prefix = {}
    for order in permutations(cols, depth):
        hidden = set(cols).difference(order)
        # Complete any list in column order, then test if future questions leaked.
        x, src, dst = play(order + tuple(sorted(hidden)), hidden)
        assert src in hidden and dst in hidden and src != dst
        z = x.copy()
        z[src] -= 1
        z[dst] += 1
        for y in x, z:
            assert len(y) == len(c) and sum(y) == total
            assert all(0 <= b <= a for a, b in zip(c, y))
        assert vote(c, u, v, x) and not vote(c, u, v, z), (name, order, x, z)
        for i in range(1, depth):
            assert by_prefix.setdefault(order[:i], x[order[i - 1]]) == x[order[i - 1]]
    counts[name] += perm(len(c), depth)
    cases[name] += 1


def ordered(order, group):
    return [i for i in order if i in group]


def tail(g, t, av, j, extra):
    """Small tail contradiction with one added position, or direct depth bound."""
    T = t + 1
    p = 5 + g  # All column indices here are zero-based.
    c = [T + 2] * 5 + [T] * (g + 1) + [T if extra else t]
    k = sum(a > T for a in av)
    u = T + sum(av)
    v = sum(c[2:5]) - t

    def play(order, hidden):
        w = ordered(order, {2, 3, 4})
        m = ordered(order, set(range(k, 2)) | set(range(5, p + 1 + extra)))
        x = [0] * len(c)
        x[w[0]], x[m[-1]] = j, T
        for i, a in zip(list(range(k)) + m[:2-k], av):
            x[i] = a
        if m[-1] not in hidden:
            return x, next(i for i in range(k) if i in hidden), w[-1]
        if (g or extra) and m[-2] in hidden:
            return x, m[-1], m[-2]
        return x, m[-1], w[-1]

    verify("tail" if extra else "depth", c, u + j, u, v, g + 2 + extra, play)


def common(g, t, shared):
    T = t + 1
    C = 2 * T
    p = 5 + g
    c = [C] * 4 + [T if shared else C] + [T] * (g + 1) + [1]
    left, right = ({0, 4}, {1, 4}) if shared else ({0, 1}, {2, 3})
    u = sum(c[i] for i in left) + T

    def play(order, hidden):
        first = ordered(order, left ^ right)[0]
        a = right if first in left else left
        w = ordered(order, set(range(5)) - a)
        m = ordered(order, range(5, p + 1))
        x = [0] * len(c)
        x[m[-1]], x[w[0]] = T, t
        for i in a:
            x[i] = c[i]
        if len(hidden.intersection(range(5, p + 2))) >= 2:
            return x, m[-1], p + 1 if p + 1 in hidden else m[-2]
        return x, next(i for i in a if i in hidden), w[-1]

    verify("common", c, u + t, u, 3 * C - t, g + 3, play)


def gap(t, av, j, L):
    T, k = t + 1, sum(a > t + 1 for a in av)
    r = max(0, j - sum(L) + 1)
    # Take equality in the negation of (6), with W = {2, 3, 4}.
    c = [T + 2] * 4 + [T + t - r, T] + L
    c[:4] = [max(c)] * 4
    u, v = T + sum(av), sum(c[2:5]) - t

    def play(order, hidden):
        x = [0] * len(c)
        b = ordered(order, {2, 3})
        m = ordered(order, set(range(k, 2)) | {4, 5})
        special = ordered(order, {4, 5})[0]
        others = [i for i in m if i != special]
        for i, a in zip(list(range(k)) + others[:-1], av):
            x[i] = a
        x[6], x[special], x[m[-1]] = j - r, r, T
        if m[-1] not in hidden:
            return x, next(i for i in range(k) if i in hidden), b[-1]
        if b[-1] in hidden:
            return x, m[-1], b[-1]
        if all(i in hidden for i in range(6, len(c))):
            return x, m[-1], next(i for i in range(6, len(c)) if x[i] < c[i])
        assert all(i in hidden for i in m)
        if r == t:
            assert j == t and L == [1] and x[order[2]] == 0
            x[order[2]], x[special] = 1, r - 1
            counts["third reply = 1"] += 1
        return x, m[-1], special

    verify("p=6 gap", c, u + j, u, v, 3, play)


def outside(g, s, t, d, a, j, K, in_w):
    """External companions. Include the shortage and the r = 1 replacement."""
    T = t + 1
    L = [s] * (d - in_w + 1)
    r = max(0, j - g * s - sum(L) + 1)
    C = T + K - r + 1
    c = [C] * 3 + [T] * (3 + g) + L
    A0 = [3] if d == 1 else []
    u = sum(a for _ in A0) + T + d * s
    ell = 6 + g

    def play(order, hidden):
        w = ordered(order, range(3))
        n = ordered(order, range(3 + len(A0), ell))
        x = [0] * len(c)
        x[n[-1]] = T
        if A0:
            x[3] = a
        if s >= 2:
            companions = A0 + w[:in_w] + list(range(ell, ell + d - in_w))
            for i in companions[len(A0):]:
                x[i] = s
            remaining = j
            for i in n[:-1]:
                x[i] = min(remaining, s - 1)
                remaining -= x[i]
            if remaining:
                assert remaining == 1 and d == 1 and g == 0
                x[ell if in_w else w[0]] = 1
        else:
            x[w[0]], x[ell] = K, 1
            for i in n[:d + j - K - 1]:
                x[i] = 1
            companions = [ell] + A0
        if n[-2] in hidden:
            return x, n[-1], n[-2]
        if n[-1] in hidden:
            return x, n[-1], w[-1]
        return x, next(i for i in companions if i in hidden), w[-1]

    verify("external", c, u + j, u, 3 * C - K, g + 3, play)


def terminal(g, s, t, d, a, j, K, in_w):
    """Test every completion of a synthetic first reply with a boundary transfer."""
    T = t + 1
    L = [s] * (d - in_w + 1)
    r = max(0, j - g * s - sum(L) + 1)
    C = T + K - r + 1
    c = [C] * 3 + [T] * (3 + g) + L
    p = 5 + g
    A0 = [a] if d == 1 else [a, s]
    u, v = sum(A0) + T + d * s, 3 * C - K
    base = [in_w * s + j, 0, 0] + A0 + [0] * (p - 3 - len(A0))
    win = base + [T] + [s] * (d - in_w) + [0]
    fail = win.copy()
    fail[p] -= 1
    fail[-1] += 1
    assert vote(c, u, v, win) and not vote(c, u, v, fail)
    for b in range(3):
        for rest in product(*(range(cap + 1) for cap in c[p:])):
            x = base + list(rest)
            x[b] += u + j - sum(x)
            if 0 <= x[b] <= C:
                alternate = (r > 0 and x[p] + sum(x[:3]) - x[b] <= K - (C - T))
                assert vote(c, u, v, x) == (x[p] >= T or alternate)
                counts["terminal completions"] += 1
                counts["alternate only"] += int(alternate and x[p] < T)
        cases["terminal completions"] += 1


def matching():
    """Project's h=k=q=3 example, all feasible rows and all three omitted indices."""
    c = [6, 4, 4, 4, 3, 3, 3, 1, 1, 1]
    for b in (1, 2, 3):
        visible = [i for i in range(6) if i != b]
        for answers in product(*(range(c[i] + 1) for i in visible)):
            x = [0] * len(c)
            for i, value in zip(visible, answers):
                x[i] = value
            by_b, by_p, by_both = {}, {}, {}
            for rest in product(range(4), range(2), range(2), range(2)):
                x[b] = 12 - sum(answers) - sum(rest)
                if not 0 <= x[b] <= c[b]:
                    continue
                x[6:] = rest
                decision = vote(c, 12, 12, x)
                for table, key in [(by_b, x[b]), (by_p, x[6]), (by_both, (x[b], x[6]))]:
                    table.setdefault(key, set()).add(decision)
                counts["matching completions"] += 1
            if not by_b:
                continue
            assert all(len(group) == 1 for group in by_both.values())
            boundary = any(len(group) == 2 for group in by_b.values())
            assert all(len(group) == 1 for group in (by_p if boundary else by_b).values())
            counts["ask p" if boundary else "ask b"] += 1
            cases["matching completions"] += 1


def main():
    for t in (1, 2, 3):
        for av in [(t, t), (t + 1, t), (t + 2, t), (t + 2, t + 1), (t + 3, t + 2)]:
            for j in sorted({0, t - 1, t}):
                for L in ([1], [t], [t, 1]) if t > 1 else ([1], [1, 1]):
                    gap(t, av, j, L)
            if t <= 2:
                for g, j, extra in product((0, 1), (0, t), (0, 1)):
                    tail(g, t, av, j, extra)
    for g, t, shared in product((0, 1), (1, 2), (False, True)):
        common(g, t, shared)
    for g, s, d, in_w in product((0, 1), (1, 2), (1, 2), (0, 1)):
        for t in (s, s + 1):
            for a in ([s, t + 1] if d == 1 else [s]):
                for j, K in [(0, 0), (0, s), (s, s)]:
                    if in_w and K < s:
                        continue
                    if s >= 2 or d + j > K:
                        outside(g, s, t, d, a, j, K, in_w)
                    else:
                        terminal(g, s, t, d, a, j, K, in_w)
    for g, s in product((0, 1), (1, 2)):
        for t in (s, s + 1):
            for j, K in [(0, 0), (0, s), (s, s)]:
                terminal(g, s, t, 0, t + 1, j, K, 0)
    matching()
    for key in counts:
        print(f"{key:22} {counts[key]:8d}", f"({cases[key]} cases)" if cases[key] else "")


if __name__ == "__main__":
    main()
