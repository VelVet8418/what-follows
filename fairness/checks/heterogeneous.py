"""Compare raw EFX and the proposed heterogeneous criterion on all labelled words."""
from itertools import permutations, product
from functools import lru_cache

def raw_checker(m):
    # A permutation of the observer's scores assigns one score to each named good.
    @lru_cache(None)
    def feasible(scores, own):
        return [v for v in permutations(scores)
                if all(v[t] == max(v[t:]) for t in own)]

    @lru_cache(None)
    def arc(scores, own, other):
        for v in feasible(scores, own):
            own_value = sum(v[t] for t in own)
            for removed in other:
                if sum(v[t] for t in other if t != removed) > own_value:
                    return False
        return True

    def raw(w, table):
        bundles = [tuple(t for t in range(m) if w[t] == i) for i in range(len(table))]
        return all(arc(table[i], b, c) for i, b in enumerate(bundles)
                   for j, c in enumerate(bundles) if i != j)
    return raw

def proposed(w, table):
    s = 2*len(table)-len(w)
    if any(w.count(i) != 1 for i in w[:s]):
        return False
    for i, scores in enumerate(table):
        if i in w[:s]:
            continue
        if w.count(i) != 2:
            return False
        if i != w[s] and sum(scores[t] for t, x in enumerate(w) if x == i) < scores[0]:
            return False
    return True

def run(label, table):
    n, m = len(table), len(table[0])
    assert n >= 2 and n < m <= 2*n
    for a in table:
        assert len(a)==m and all(x>y for x,y in zip(a,a[1:]+(0,)))
        assert a[1]+a[2]>a[0]
    raw = raw_checker(m)
    count = 0
    for w in product(range(n),repeat=m):
        ok = raw(w, table)
        if ok != proposed(w, table):
            raise AssertionError((w, table, ok))
        count += int(ok)
    print(label, n,m,n**m,count,0,flush=True)
    return count

if __name__ == '__main__':
    print('case n m words valid disagreements')
    for n in (2,3,4):
        for m in range(n+1,2*n+1):
            run('curved',tuple(tuple(55 + (m-t)**2 + i*(m-t) for t in range(m))
                               for i in range(n)))
    tight = ((100,65,39,30,24,13,6,1), (100,63,42,31,22,16,5,2),
             (100,62,40,32,23,11,7,3), (100,60,41,34,29,19,13,4))
    for n in (2,3,4):
        for m in range(n+1,2*n+1):
            run('tight',tuple(a[:m] for a in tight[:n]))
    run('mixed', (tight[0][:6], (100,93,80,45,20,7), (100,84,67,35,13,4)))
    run('equality', ((100,81,75,50,32,8), (100,75,59,42,24,7), (100,77,61,39,27,6)))
