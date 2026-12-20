"""Direct checks for SMALL_SHARPNESS.md. Run python -B check_small_sharpness.py."""

from itertools import combinations


def rows(c, R):
    def extend(k, r, room, x):
        if k == len(c)-1:
            assert 0 <= r <= c[k]
            yield x + (r,)
            return
        room -= c[k]
        for t in range(max(0, r-room), min(c[k], r)+1):
            yield from extend(k+1, r-t, room, x+(t,))
    yield from extend(0, R, sum(c), ())


def check(a, p, s):
    assert 2 <= a <= p and s >= 1
    N = 2*p+5
    middle = tuple(range(p+3, 3, -1))
    c = (N,)*(a-1) + middle + (2,) + (1,)*s
    R, V = (a-1)*N+1, sum(middle)-1
    B = a+p-1

    def yes(x):
        assert sum(x) == R and all(0 <= v <= cap for v, cap in zip(x, c))
        y = tuple(cap-v for cap, v in zip(c, x))
        return sum(sorted(x)[-a:]) >= R and sum(sorted(y)[-p:]) >= V

    def plan(x):
        first = x[:a-1]
        if min(first) == 0:
            return False
        T = R - sum(first)
        if T == 1:
            return True
        if T == 2:
            return x[B] == T
        if T in middle and N-T+1 in first:
            return x[a-1+middle.index(T)] == T
        return False

    tables = passing = 0
    for x in rows(c, R):
        tables += 1
        result = yes(x)
        assert result == plan(x), (c, x)
        support = sum(v > 0 for v in x)
        assert support >= a and (not result or support == a)
        passing += result
    assert passing == a*(p+1) + s

    # All listed pairs have explicit opposite tables. The plan accesses
    # only the first a+p positions, proving the matching fixed upper bound.
    def success(w, i=0):
        x = [N]*(a-1) + [0]*(len(c)-a+1)
        x[w] = c[w]
        x[i] -= c[w]-1
        assert yes(x)
        return x

    def transfer(x, donor, recipient):
        z = x.copy()
        z[donor] -= 1
        z[recipient] += 1
        assert not yes(z), (c, x, z)

    edges = 0
    for i, j in combinations(range(len(c)), 2):
        if i > B:
            continue
        if j < a-1:
            transfer(success(a-1, i), j, i)
        elif i < a-1:
            transfer(success(B if j != B else a-1), i, j)
        else:
            transfer(success(i), i, j)
        edges += 1

    # This passing row needs a disclosures. Check every (a-1)-subset.
    x = success(B)
    certificates_excluded = 0
    for S in combinations(range(len(c)), a-1):
        i = next(k for k, v in enumerate(x) if k not in S and v)
        j = next(k for k, v in enumerate(x) if k not in S and not v)
        transfer(x, i, j)
        certificates_excluded += 1
    print(a, p, s, tables, passing, edges, certificates_excluded)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Checks require assertions")
    print("a p s tables passing pair_transfers excluded_(a-1)_sets")
    for a, p, s in [(2, 2, 1), (2, 3, 1), (3, 3, 1), (3, 3, 2),
                    (2, 5, 1), (3, 4, 1), (4, 4, 1)]:
        check(a, p, s)
