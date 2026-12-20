"""Recount by Anholcer et al. (2026), Eq. (2.1), h=1. Python 3.9+."""
from functools import cache
from math import factorial, comb

def defect(m, own, other):
    """Bit t-1 is turn t. Other must be nonempty."""
    last = 1 << (other.bit_length() - 1)
    height = base = gain = 0
    third = []
    heights = [0]
    for k in range(m):
        x = 1 << k
        step = 0
        if x & own:
            step = -1
        elif x & other:
            if x != last:
                step = 1
        else:
            third.append(k + 1)
        height += step
        heights.append(height)
        base += step * (m - k)
    for t in third:
        gain += max(heights[t:]) - heights[t]
    return base + gain

def count(n, m):
    @cache
    def fails(i, j):
        return defect(m, i, j) > 0

    # Enumerate partitions of turns into n nonempty bundles by first appearance.
    # A missing player sees at least one other with two goods since m>n.
    masks = [0] * n
    checked = 0
    winners = []
    def visit(t, used):
        nonlocal checked
        if t == m:
            checked += 1
            for i in masks:
                for j in masks:
                    if i != j and fails(i, j):
                        return
            winners.append(tuple(masks))
            return
        x = 1 << t
        start = used if n - used == m - t else 0
        for a in range(start, min(used+1, n)):
            masks[a] |= x
            visit(t+1, used + (a == used))
            masks[a] ^= x
    visit(0, 0)
    onto = sum((-1)**(n-j)*comb(n,j)*j**m for j in range(n+1))
    assert checked*factorial(n) == onto
    print(n, m, checked, len(winners), len(winners)*factorial(n))
    fails.cache_clear()

if __name__ == '__main__':
    assert defect(5, 0b10100, 0b01010) == 1  # Example 2.6
    print('n m checked_orbits winning_orbits winning_words')
    for n in range(3,7):
        for m in (2*n-1, 2*n):
            count(n, m)
