# See BOUNDARY_LOW.md. SPDX-License-Identifier: MIT
from functools import cache
from itertools import product

S = frozenset(range(6))


def roots(f, l, h):
    @cache
    def go(active, free, short):
        if not active:
            return True
        if len(free) == 3:
            if all(not t & free or free <= t for t in active):
                return True
            if short:
                return False
        if len(free) == 2:
            return all((not t & free and t in l) or (free <= t and t in h) for t in active)
        return any(ask(active, free, i, short) for i in free)

    def ask(active, free, i, short):
        return all(
            go(frozenset(t for t in active if (i in t) == side), free - {i}, short)
            for side in (False, True)
        )

    return {i for i in S if ask(f, S, i, False)} | ({6} if go(f, S, True) else set())


family = frozenset(frozenset((0, 1, i)) for i in range(3, 6))
choices = roots(family, family, frozenset())
assert choices == {3, 4, 5}
assert sorted(choices) == [3, 4, 5]


@cache
def parts(n, t):
    return [a for a in product(range(t + 1), repeat=n) if sum(a) == t]


@cache
def solve(x, y, alpha, v, r=0, s=0):
    # charges indicated by r,s. assume charged capacity enough to leave 2
    B = 3 - alpha
    if r > alpha or s > B:
        return False
    for d in range(1, alpha - r + 2):
        f = d + 2 - alpha + r - s - v
        if not 1 <= f <= B - s + 1:
            continue
        for D in parts(len(x), d):
            for F in parts(len(y), f):
                if len(x) + len(y) == 3 and (not D[0] or not F[0]):
                    continue
                if any(b > a for a, b in zip(x + y, D + F)):
                    continue
                if d + r > alpha and min([a - b for a, b in zip(x, D)] + [max(3 - r, 2)]) >= max(
                    [s, v, *F]
                ):
                    return True
                if f + s > B and min([a - b for a, b in zip(y, F)] + [max(3 - s, 2)]) >= max(
                    [r, 2 - v, *D]
                ):
                    return True
    return False


cases = 0
for nx, ny in [(1, 2), (2, 1), (1, 3), (2, 2), (3, 1)]:
    for alpha in range(4):
        for r in range(max(1, alpha)):
            for s in range(max(1, 3 - alpha)):
                if nx == 3 and r or ny == 3 and s:
                    continue
                x, y = (3,) * nx, (3,) * ny
                cases += 1
                if nx + ny == 3:
                    if nx == 2 and alpha == 2 and not r:
                        x = (3, 4)
                    for xx in (x, x[::-1]):
                        assert any(solve(xx, y, alpha, v, r, s) for v in range(3))
                elif nx == 1 and alpha in [2, 3] and not r:
                    assert solve(x, y, alpha, 0)
                    assert solve(x, y, alpha, 1, 1, 0)
                    if alpha == 2:
                        assert solve((4,), y, alpha, 1)
                    else:
                        assert solve(x, (4, 4, 4), alpha, 1)
                else:
                    assert solve(x, y, alpha, int(s != 2), r, s)
assert solve((3,), (3, 3, 3), 1, 1, 1, 0)
for a in range(4):
    assert solve((3,), (3, 3, 3), a, 0)
assert cases == 44
print({"possible roots": sorted(choices), "small leaf configurations": cases})
print("exceptions 0")
