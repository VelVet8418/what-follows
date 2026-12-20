"""Check two timing-sensitive reply rules in BATCH_PROOF.md.

Each finite example tests every order of distinct questions through the
claimed ambiguous depth. The checker verifies both completions against
the original peak decision and compares all answers on common prefixes.
These are tests of reply rules. No claim about the optimal prefix or
the optimal query complexity of the generated examples is needed.
"""
from collections import Counter
from itertools import permutations


def fill(amount, capacities):
    result = []
    for cap in capacities:
        take = min(cap, amount)
        result.append(take)
        amount -= take
    assert amount == 0
    return result


def shifted(x, i, j):
    assert i != j
    z = list(x)
    z[i] -= 1
    z[j] += 1
    return z


def check(name, c, R, U, V, depth, completion, stats):
    def decision(x):
        assert len(x) == len(c) and sum(x) == R
        assert all(0 <= b <= a for a, b in zip(c, x))
        y = [a-b for a, b in zip(c, x)]
        return sum(sorted(x)[-2:]) >= U and sum(sorted(y)[-2:]) >= V

    seen = {}
    stats[name, "examples"] += 1
    for order in permutations(range(len(c)), depth):
        yes, no = completion(order)
        assert decision(yes) and not decision(no), (name, c, R, U, V, order, yes, no)
        for pos, question in enumerate(order):
            assert yes[question] == no[question], (name, order, yes, no)
            prefix = order[:pos+1]
            assert seen.setdefault(prefix, yes[question]) == yes[question], (name, prefix)
        stats[name, "orders"] += 1
    stats[name, "prefixes"] += len(seen)


def arrange(group, order):
    return [i for i in order if i in group] + [i for i in group if i not in order]


def check_choice(t, alpha, r, values, donor, stats):
    # Section 3, one reserved position among two possible witnesses.
    # The donor is the only tail column. Values are ordered as in the proof.
    T = t+1
    g = len(values)
    j = g+4
    A = 3
    b, h1, h2 = 0, 1, 2
    mobile = alpha <= T
    M = tuple(i for i in range(1, j) if i != A or mobile)
    k = len(M)
    c = (4*T, 3*T, 3*T, max(alpha, T)) + (T,)*g + (t,)
    U = alpha+T
    V = c[b]+c[h1]-r
    R = U+r+sum(values)+donor-1
    assert 0 <= r <= t and (values[-1] > 0 or not any(values))

    def completion(order):
        # Complete shorter internal transcripts through k-1 internal queries.
        internal = M+(j,)
        offered = arrange(internal, order)[:k-1]
        first = next((i for i in offered if i == h1 or i == h2), None)
        yes = [0]*len(c)
        yes[b] = r
        ordinary = [i for i in offered if i != first and i != j]
        if mobile:
            yes[ordinary.pop(0)] = alpha
        else:
            yes[A] = alpha
        for i, v in zip(ordinary, values):
            yes[i] = v
        if first is None:
            # No member of the two alternatives has been asked by k-1.
            yes[j] = donor if any(values) else donor-1
            if any(values):
                yes[offered[-1]] -= 1
            yes[h2] = T
            no = shifted(yes, h2, h1)
        else:
            free = [i for i in internal if i not in offered]
            assert len(free) == 2
            recipient, other = free  # j, if hidden, is last in internal
            yes[recipient] = T
            if j == other:
                yes[j] = donor-1
            elif any(values):
                yes[j] = donor
                yes[other] = values[-1]-1
            else:
                yes[j] = donor-1
            no = shifted(yes, recipient, other)
        if sum(i in internal for i in order) == k:
            assert not mobile
            no = shifted(yes, A, b)
        return yes, no

    check("Section 3", c, R, U, V, g+2, completion, stats)


def check_timing(t, alpha, g, tail, K, delta, stats):
    # Section 4. Choose large witness capacities so that the failure
    # criterion holds directly, independently of the general proof.
    T = t+1
    W = (0, 1)
    A = 2
    mobile = alpha <= T
    big = 3*T+alpha
    c = (big, big, max(alpha, T)) + (T,)*(g+1) + tail
    L = tuple(range(g+4, len(c)))
    M = tuple(range(A if mobile else A+1, g+4))
    k = len(M)
    U = alpha+T
    V = 2*big-K
    R = U+K+delta
    h = max(1, delta-g*t+1)
    values = fill(delta-h, [t]*g)
    assert values[-1] < t
    bounds = [min(c[i], t) for i in L]

    def completion(order):
        yes = [0]*len(c)
        w1, w2 = arrange(W, order)
        yes[w1] = K
        first_l = next((z for z, i in enumerate(order) if i in L), None)
        before = k if first_l is None else sum(i in M for i in order[:first_l])
        adjusted = before == k-1
        for i, v in zip(L, fill(h-int(adjusted), bounds)):
            yes[i] = v
        positions = arrange(M, order)
        companion = positions.pop(0) if mobile else A
        yes[companion] = alpha
        for i, v in zip(positions[:-2], values[:-1]):
            yes[i] = v
        if before < k-1:
            small, peak = positions[-2:]
        else:
            peak, small = positions[-2:]
        yes[peak] = T
        yes[small] = values[-1]+int(adjusted)
        count = sum(i in M for i in order)
        if count <= k-2:
            move = peak, small
        elif count == k-1:
            if peak not in order:
                move = peak, w2
            elif not mobile and A not in order:
                move = A, small
            elif first_l is None:
                move = next(i for i in L if yes[i]), w2
            else:
                move = small, w2
        else:
            assert count == k
            if not mobile and A not in order:
                move = A, w2
            else:
                move = next(i for i in L if yes[i]), w2
        return yes, shifted(yes, *move)

    check("Section 4", c, R, U, V, g+2, completion, stats)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so that the checks execute")
    stats = Counter()
    for t in (1, 2, 3):
        for alpha in (t, t+1, t+2):
            for g in (1, 2):
                for K in range(t+1):
                    for values in sorted({(0,)*g, (t,)*g, (0,)*(g-1)+(1,)}):
                        for donor in sorted({1, t}):
                            check_choice(t, alpha, K, values, donor, stats)
                    for tail in sorted({(1,), (t,), (t+1,), (t, 1)}):
                        H = sum(min(u, t) for u in tail)
                        for delta in range(1, g*t+H):
                            check_timing(t, alpha, g, tail, K, delta, stats)
    for key in sorted(stats):
        print(*key, stats[key])


if __name__ == "__main__":
    main()
