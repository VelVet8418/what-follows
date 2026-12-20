"""Check rank-two fixed lists directly, without importing any project solver.

Run from tourism/portfolio with Python 3.10+. Optional arguments are the path
to the tourism directory and the path to the portfolio CSV, respectively.
"""
from collections import Counter
from csv import DictReader
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import sys


def level(caps, need):
    """Sorted caps. Least integral level attaining min(need, sum(caps))."""
    if not caps or need <= 0:
        return 0
    n = len(caps)
    for i, cap in enumerate(caps):
        if need <= (n-i)*cap:
            return (need+n-i-1)//(n-i)
        need -= cap
    return caps[-1]


def directed(c, R, u, v, i, j, order):
    """Seek failure on row x followed by success after +1 at i and -1 at j."""
    D = R-u
    if D < 1 or u < 2 or c[i] < 2:
        return None
    for partner in reversed(order):
        if partner in (i,j) or c[i]+c[partner] <= u:
            continue
        # The top two in x before the move are t and u-t, at i,partner.
        outside = [k for k in order if k not in (i,partner)]
        caps = [c[k] for k in outside]
        if sum(caps) < D:
            continue
        b = level(caps,D)
        L = max(b,u-c[partner])
        H = min(u-b,c[i]-1)
        if L > H:
            continue
        rest = [k for k in outside if k != j]
        # Contribution of i and partner to the complementary witness is z+slope*t.
        # W contains the remaining q witness indices, taken from outside.
        for q,z,slope in ((2,0,0),(1,c[i]-1,-1),(1,c[partner]-u,1),(0,c[i]+c[partner]-u-1,0)):
            for takes_j in range(min(1,q)+1):
                n = q-takes_j
                if n>len(rest):
                    continue
                W = rest[len(rest)-n:] + ([j] if takes_j else [])
                base = z+sum(c[k] for k in W)
                if base+slope*(H if slope>0 else L)<=v:
                    continue
                free = [k for k in outside if k not in W]
                other = [c[k] for k in free]
                K = D-takes_j
                # min(K, sum min(other, min(t,u-t))) grows by at least one
                # per step up to p. Its plateau is [p,u-p] before clipping.
                p = min(u//2,level(other,K))
                t = min(H,max(L,u-p if slope>0 else p))
                s = min(t,u-t)
                penalty = max(0,K-sum(min(a,s) for a in other))
                if base+slope*t-penalty <= v:
                    continue
                # Attain this upper bound. Reserve a transferable unit at j,
                # then fill outside the complementary witness first.
                x = [0]*len(c)
                x[i],x[partner],x[j] = t,u-t,1
                left = D-1
                for k in free+W:
                    add = min(left,min(c[k],s)-x[k])
                    x[k] += add
                    left -= add
                assert left == 0
                return tuple(x)
    return None


def peak(x):
    a,b = sorted(x)[-2:]
    return a+b


def complement(c,x):
    return tuple(a-b for a,b in zip(c,x))


def graph(c,R,u,v):
    """Negative and positive endpoints are constructed and checked for every edge."""
    m = len(c)
    assert m>=3 and min(c)>0 and 0<R<sum(c)
    order = sorted(range(m),key=c.__getitem__)
    adj = [0]*m
    def label(x):
        return peak(x)>u and peak(complement(c,x))>v
    for a,b in combinations(range(m),2):
        for i,j,reverse in ((a,b,False),(b,a,False),(a,b,True),(b,a,True)):
            if reverse:
                x = directed(c,sum(c)-R,v,u,i,j,order)
            else:
                x = directed(c,R,u,v,i,j,order)
            if x is None:
                continue
            y = list(x)
            y[i] += 1
            y[j] -= 1
            if reverse:
                x,y = complement(c,x),complement(c,y)
            assert sum(x)==sum(y)==R
            assert all(0<=r<=cap and 0<=s<=cap for r,s,cap in zip(x,y,c))
            assert not label(x) and label(y)
            adj[a] |= 1<<b
            adj[b] |= 1<<a
            break
    return adj


def independent(adj,mask):
    while mask:
        low = mask & -mask
        mask ^= low
        if adj[low.bit_length()-1] & mask:
            return False
    return True


def verify_list(adj,F,omitted):
    m = len(adj)
    assert 0<=F<m and len(omitted)==len(set(omitted))==m-F
    assert all(0<=j<m for j in omitted)
    assert independent(adj,sum(1<<j for j in omitted))
    # Every larger independent set would contain a subset of size m-F+1.
    checked = 0
    for subset in combinations(range(m),m-F+1):
        assert not independent(adj,sum(1<<j for j in subset))
        checked += 1
    return checked


def load(root):
    source = root/'eu27.csv'
    assert sha256(source.read_bytes()).hexdigest() == 'e87aac0a85436e2e1eaee8b8c7f0843c30cbc882a399df4b1bd6ac0c31627712'
    data = {}
    with source.open(encoding='utf-8-sig',newline='') as stream:
        for row in DictReader(stream):
            if len(row['geo'])!=4 or row['flags']:
                continue
            months = tuple(row[f'M{i:02}'] for i in range(1,13))
            if not all(months):
                continue
            key = row['geo'],int(row['year'])
            cells = tuple(map(int,months))
            assert min(cells)>=0 and sum(cells)==int(row['TOTAL'])>0
            item = data.setdefault(key,{})
            assert row['residence'] not in item
            item[row['residence']] = cells
    valid = {}
    for key,item in data.items():
        if set(item)=={'DOM','FOR','TOTAL'}:
            d,f,c = (item[t] for t in ('DOM','FOR','TOTAL'))
            assert complement(c,d)==f
            valid[key] = d,f,c
    return valid


def portfolio(root,filename):
    data = load(root)
    remaining = {(g,t) for g,t in data if (g,t-1) in data}
    assert len(remaining)==1136
    counts = Counter()
    edges = excluded = 0
    signature = sha256()
    with filename.open(encoding='utf-8',newline='') as stream:
        for row in DictReader(stream):
            g,t = row['geo'],int(row['year'])
            remaining.remove((g,t))
            d,f,c = data[g,t]
            old_d,old_f,_ = data[g,t-1]
            R = sum(d)
            u = R*peak(old_d)//sum(old_d)
            v = sum(f)*peak(old_f)//sum(old_f)
            adj = graph(c,R,u,v)
            F = int(row['F'])
            omit = [int(k)-1 for k in row['omit'].split()]
            excluded += verify_list(adj,F,omit)
            counts[F] += 1
            edges += sum(x.bit_count() for x in adj)//2
            signature.update(f'{g},{t},'.encode()+','.join(map(str,adj)).encode()+b'\n')
    assert not remaining
    print('Verified lists',sum(counts.values()),dict(sorted(counts.items())))
    print('Pairs',66*sum(counts.values()),'flip witnesses',edges,'larger sets excluded',excluded)
    print('SHA-256 of graph rows',signature.hexdigest())


def tiny():
    """Directly enumerate bounded tables. Do not use an optimized search for reference labels."""
    rows = trials = 0
    for m in range(3,7):
        for c in combinations_with_replacement(range(1,5),m):
            if sum(c)>13:
                continue
            order = list(range(m))
            best = {}
            for x in product(*(range(cap+1) for cap in c)):
                R = sum(x)
                if not 0<R<sum(c):
                    continue
                rows += 1
                u = peak(x)
                for i,j in product(order, repeat=2):
                    if i==j or x[i]==c[i] or x[j]==0:
                        continue
                    z = list(x)
                    z[i] += 1
                    z[j] -= 1
                    if peak(z)>u:
                        key = R,u,i,j
                        best[key] = max(best.get(key, -1),peak(complement(c,z)))
            for R in range(1,sum(c)):
                for i,j in product(order, repeat=2):
                    if i==j:
                        continue
                    for u in range(min(R,peak(c))+1):
                        score = best.get((R,u,i,j),-1)
                        assert directed(c,R,u,score,i,j,order) is None
                        if score != -1:
                            x = directed(c,R,u,score-1,i,j,order)
                            assert x is not None
                            z = list(x)
                            z[i] += 1
                            z[j] -= 1
                            assert sum(x)==R and all(0<=a<=k and 0<=b<=k for a,b,k in zip(x,z,c))
                            assert peak(x)==u and peak(z)==u+1 and peak(complement(c,z))==score
                        trials += 1
    print('Tiny rows',rows,'directed boundaries',trials)


def all_lists():
    """Decide sufficiency from projections of every full table, for every possible list."""
    settings = comparisons = 0
    for m in range(3,6):
        for c in combinations_with_replacement(range(1,4),m):
            if sum(c)>9:
                continue
            group = [[] for _ in range(sum(c)+1)]
            for x in product(*(range(cap+1) for cap in c)):
                group[sum(x)].append((x,peak(x),peak(complement(c,x))))
            for R in range(1,sum(c)):
                points = group[R]
                tests = []
                for mask in range(1<<m):
                    queries = [i for i in range(m) if not mask>>i&1]
                    projections = [tuple(x[i] for i in queries) for x,_,_ in points]
                    tests.append((mask,projections))
                for u,v in product({-1}|{a for _,a,b in points},{-1}|{b for _,a,b in points}):
                    labels = [a>u and b>v for _,a,b in points]
                    adj = graph(c,R,u,v)
                    for mask,projections in tests:
                        conflict = len(set(zip(projections,labels)))>len(set(projections))
                        assert independent(adj,mask)!=conflict
                        comparisons += 1
                    settings += 1
    print('Table-defined decisions',settings,'lists checked',comparisons)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    here = Path(__file__).resolve().parent
    root = Path(sys.argv[1]) if len(sys.argv)>1 else here.parent
    filename = Path(sys.argv[2]) if len(sys.argv)>2 else here/'portfolio.csv'
    tiny()
    all_lists()
    portfolio(root,filename)
