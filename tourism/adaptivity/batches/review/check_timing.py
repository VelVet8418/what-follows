"""Finite check of the scheduling lemma in section 4 of the frozen draft.

Queries within M and W are numbered by arrival. Tail labels retain their
identities. A large capacity on W realizes the second-row failure criterion
directly. We test the schedule, without assuming such instances have small D.
Run with python -B check_timing.py. Uses only the standard library.
"""
from collections import Counter
from functools import lru_cache
from itertools import product


@lru_cache(None)
def orders(g, eps, tail_size):
    """Every distinct group word, with named tail indices."""
    counts = dict(M=g+1+eps, W=2, A=1-eps)
    counts.update({str(i): 1 for i in range(tail_size)})

    def visit(word):
        if len(word) == g+2:
            yield word
            return
        for symbol in counts:
            if counts[symbol]:
                counts[symbol] -= 1
                yield from visit(word + symbol)
                counts[symbol] += 1

    return tuple(visit(''))


def fill(total, capacities):
    result = []
    for bound in capacities:
        result.append(min(total, bound))
        total -= result[-1]
    assert total == 0
    return result


def check(g, t, alpha, K, tail, delta, stats):
    T = t+1
    eps = int(alpha <= T)
    k = g+1+eps
    h = max(1, delta-g*t+1)
    assert 1 <= h <= sum(tail)
    ordinary = fill(delta-h, [t]*g)
    q = ordinary.pop()
    assert q < t
    early = ([alpha] if eps else []) + ordinary
    assert len(early) == k-2
    first = fill(h, tail)
    second = first.copy()
    donor = next(i for i, x in enumerate(first) if x)
    second[donor] -= 1

    # The vector order is M, W, L, then A if separate.
    C = 8*T
    caps = [T]*k + [C, C] + list(tail) + ([] if eps else [alpha])
    U, V, R = alpha+T, 2*C-K, alpha+T+K+delta

    def passes(x):
        assert sum(x) == R and len(x) == len(caps)
        assert all(0 <= a <= b for a, b in zip(x, caps))
        y = [b-a for a, b in zip(x, caps)]
        return sum(sorted(x)[-2:]) >= U and sum(sorted(y)[-2:]) >= V

    seen = {}
    for word in orders(g, eps, len(tail)):
        # Build the nominal passing completion from the full query order.
        # Compare actual replies at every identical prefix across all futures.
        m = word.count('M')
        w = word.count('W')
        a_hidden = not eps and 'A' not in word
        asked_tail = any(c.isdigit() for c in word)
        first_l = next((i for i, c in enumerate(word) if c.isdigit()), len(word))
        m_before_l = word[:first_l].count('M')
        before = asked_tail and m_before_l < k-1
        between = asked_tail and m_before_l == k-1
        pair = [q, T] if before else [T, q+int(between)]
        it, iq = (k-1, k-2) if before else (k-2, k-1)
        x = early + pair + [K, 0] + (second if between else first)
        if not eps:
            x.append(alpha)
        assert passes(x)
        indices = {'A': len(x)-1, 'W': k, 'M': 0}
        indices.update({str(i): k+2+i for i in range(len(tail))})
        asked = set()
        for i, c in enumerate(word):
            j = indices[c]
            assert j not in asked
            asked.add(j)
            assert x[j] == seen.setdefault(word[:i+1], x[j])
            indices[c] += 1

        last_w, a, positive_l = k+1, len(x)-1, k+2+donor
        if m <= k-2:
            src, dst, case = it, iq, 'two M hidden'
        elif m == k-1 and before:
            assert w <= 1
            src, dst, case = it, last_w, 'T hidden'
        elif m == k-1 and a_hidden:
            src, dst, case = a, iq, 'q or q+1 hidden, A hidden'
        elif m == k-1 and asked_tail:
            assert between and not w
            src, dst, case = iq, last_w, 'q+1 hidden, shift to W'
        elif m == k-1:
            assert w <= 1
            src, dst, case = positive_l, last_w, 'q hidden, shift to W'
        elif a_hidden:
            assert w <= 1
            src, dst, case = a, last_w, 'M exhausted, A hidden'
        else:
            assert not w and not asked_tail
            src, dst, case = positive_l, last_w, 'M exhausted, shift to W'

        assert src not in asked and dst not in asked and src != dst
        x[src] -= 1
        x[dst] += 1
        assert not passes(x)
        if case.endswith('shift to W'):
            assert sum(x[k:k+2]) == K+1
            assert sum(x[k+2:k+2+len(tail)]) == h-1
            assert sum(sorted(x)[-2:]) == U
        else:
            assert sum(sorted(x)[-2:]) == U-1
        stats[case] += 1


if __name__ == '__main__':
    assert __debug__
    stats = Counter()
    tests = 0
    for g, t in product(range(1, 4), repeat=2):
        for alpha, K, tail in product((t, t+1, t+2), range(t+1), ((1,), (t, 1))):
            for delta in range(1, g*t + sum(tail)):
                check(g, t, alpha, K, tail, delta, stats)
                tests += 1
    print(f'{tests} parameter tuples, {sum(stats.values())} query words')
    for case, n in stats.items():
        print(f'{n:7}  {case}')
