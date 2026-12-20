"""Direct table enumeration for the long-prefix review. Standard library only."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from pathlib import Path
from hashlib import sha256

EXPECTED='087c2f548d85d9ed39b3e5c44c8f89eac5a5e78364530768b1f41328e5781f86'
counts=Counter()
sample={}


def rows(c,R):
    if not c:
        if R==0:
            yield ()
        return
    for a in range(max(0,R-sum(c[1:])),min(R,c[0])+1):
        for t in rows(c[1:],R-a):
            yield (a,*t)


def complement(c,x):
    return tuple(t-a for t,a in zip(c,x))


def top(x,k):
    return sum(sorted(x)[-k:])


def tests(values):
    largest=max(values)
    return sorted(set([min(values)]+[v+1 for v in values if v<largest]))


def partition(X):
    result=[]
    for j in range(len(X[0])):
        masks={}
        for i,x in enumerate(X):
            masks[x[j]]=masks.get(x[j],0)|(1<<i)
        result.append(tuple(masks.values()))
    return result


def child(mask,bins):
    return [m&mask for m in bins if m&mask]


def tree_test(X,classes,yes):
    """Existence of a depth-limited decision tree, using only table partitions."""
    @lru_cache(None)
    def can(mask,depth):
        if not (mask&yes and mask&~yes):
            return True
        if depth<=0:
            return False
        for query in classes:
            branches=child(mask,query)
            if len(branches)>1 and all(can(b,depth-1) for b in sorted(branches,key=int.bit_count,reverse=True)):
                return True
        return False
    return can


def prefix(X,labels):
    # X is in lexicographic order. Prefix collisions of opposite labels
    # attain their longest common prefix at an adjacent label change.
    p=0
    for a,b,s,t in zip(X,X[1:],labels,labels[1:]):
        if s!=t:
            q=next(j+1 for j,(u,v) in enumerate(zip(a,b)) if u!=v)
            p=max(p,q)
    return p


def check_boundary(c,R,h,k,U,V,X,Y,labels,P):
    # Zero-based positions below. p is the last index of the shortest sufficient prefix.
    m=len(c)
    p=P-1
    witness={}
    failures=[]
    passing={x for x,ok in zip(X,labels) if ok}
    for x,y,ok in zip(X,Y,labels):
        if ok:
            continue
        for tail in range(p+1,m):
            for direction in (-1,1):
                z=list(x)
                z[p]+=direction
                z[tail]-=direction
                if tuple(z) not in passing:
                    continue
                failures.append(x)
                counts['transfers']+=1
                assert (top(x,h)<U) != (top(y,k)<V)
                flip=top(x,h)>=U
                a,b,H,K,A,B,delta=(y,x,k,h,V,U,-direction) if flip else (x,y,h,k,U,V,direction)
                assert H<=K and delta==1
                wsets=[frozenset(S) for S in combinations([j for j in range(m) if j!=p],K)
                       if sum(b[j] for j in S)>=B]
                assert len(wsets)==1
                W=wsets[0]
                assert W==witness.setdefault(flip,W)
                assert max(W)<h+k-1
                t=a[p]
                s=sorted(a)[-H]
                J=sum(a)-A
                budget=sum(c[j] for j in W)-B
                g=P-h-k
                rho=max(0,J+1-g*s-sum(c[p+1:]))
                assert 0<=J<=budget<=s<=t
                assert max(c[p+1:])<=s and sum(a[j] for j in W)<=budget
                assert all(c[j]>c[p]+budget-rho for j in W)
                assert all(c[w]>c[j]+budget for w in W for j in range(p+1,m))
                if rho>0:
                    counts['rho_positive']+=1
                    sample.setdefault('rho',(c,R,h,k,U,V,x))
                if s<t:
                    counts['recipient_above_min']+=1
                    sample.setdefault('high',(c,R,h,k,U,V,x))
                for companions in combinations([j for j in range(m) if j not in (p,tail)],H-1):
                    if sum(a[j] for j in companions)+t+1<A:
                        continue
                    assert sum(a[j] for j in companions)+t+1==A
                    O=set(range(p))-W
                    F={j for j in O if j in companions and a[j]>s}
                    fixed=set(companions)&O
                    # (7) is strongest when F is smallest. The largest possible
                    # competing sum through one f is attained in its relaxation
                    # by fixing only F union {f} and setting all others to zero.
                    assert all(c[w]>c[o]+budget-rho for w in W for o in O-F)
                    for f in fixed:
                        upper=[c[j]-a[j] if j in F else c[j] for j in range(m) if j!=f]
                        assert c[f]-a[f]+top(upper,K-1)<B
                    external=sum(j in W or j>p for j in companions)
                    if external:
                        counts['external_sets']+=1
                        sample.setdefault('ext',(c,R,h,k,U,V,x))
                        assert (external,s,J,budget)==(1,1,0,1)
    assert failures
    if len(witness)==2:
        counts['two_orientations']+=1
        sample.setdefault('both',(c,R,h,k,U,V))
    common=set.intersection(*(set(v) for v in witness.values()))
    assert common
    for b in common:
        first=tuple(j for j in range(p) if j!=b)
        def key(x):
            return tuple(x[j] for j in first)
        ask_p={key(x) for x in failures}
        final={}
        for x,ok in zip(X,labels):
            replies=key(x)
            query=p if replies in ask_p else b
            assert final.setdefault((replies,x[query]),ok)==ok
        counts['valid_omissions']+=1
        counts['histories']+=len(final)


def examine(c,R,choices=None):
    X=list(rows(c,R))
    Y=[complement(c,x) for x in X]
    classes=partition(X)
    n=len(X)
    m=len(c)
    if choices is None:
        choices=[(h,k,None,None) for h in range(2,m-2) for k in range(2,m-h)]
    for h,k,U0,V0 in choices:
        sx=[top(x,h) for x in X]
        sy=[top(y,k) for y in Y]
        for U in tests(sx) if U0 is None else [U0]:
            for V in tests(sy) if V0 is None else [V0]:
                labels=[a>=U and b>=V for a,b in zip(sx,sy)]
                P=prefix(X,labels)
                counts['parameters']+=1
                if P<h+k:
                    continue
                counts['long']+=1
                yes=sum(1<<i for i,ok in enumerate(labels) if ok)
                feasible=tree_test(X,classes,yes)
                d=P-max(h,k)
                if feasible((1<<n)-1,d):
                    assert not feasible((1<<n)-1,d-1)
                    counts['critical']+=1
                    sample.setdefault((h,k,P-h-k),(c,R,U,V))
                    check_boundary(c,R,h,k,U,V,X,Y,labels,P)
                feasible.cache_clear()


def sweep():
    for m in range(5,9):
        for seq in combinations_with_replacement(range(1,7),m):
            if sum(seq)>14:
                continue
            for R in range(1,sum(seq)//2+1):
                examine(seq[::-1],R)
    print('grid',dict(counts),flush=True)


def special():
    global counts
    counts.clear()
    sample.clear()
    cases=[]
    for h,k,g,b in ((2,4,2,3),(3,3,0,3),(3,3,1,2),(3,4,0,2),(4,4,0,2)):
        c=(b+2,)*k+(b,)*(h+g)+(1,)
        R=b*(h-1)+1
        cases.append((c,R,h,k,R,k*(b+2)-1))
        if g==0:
            cases.append((c,b*h+1,h,k,b*h,k*(b+2)-1))
    cases.extend([
        ((5,4,4,2,1),8,2,2,7,7),
        ((11,6,5,4,2,1),12,2,3,12,14),
        ((11,11,6,5,4,2,1),23,3,3,23,14),
        ((13,7,6,5,4,2,1),14,2,4,14,21),
        ((5,5,3,3,1,1),4,2,2,4,9),
    ])
    for c,R,h,k,U,V in cases:
        before=counts['critical']
        examine(c,R,[(h,k,U,V)])
        assert counts['critical']==before+1,(c,R,h,k,U,V)
    print('selected',dict(counts),flush=True)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    assert sha256(Path(__file__).with_name('read.md').read_bytes().replace(b'\r\n',b'\n')).hexdigest()==EXPECTED
    sweep()
    special()
