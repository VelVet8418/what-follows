"""Exact first peak. Direct sorted triples and answer groups, no imports from project."""
from collections import Counter, defaultdict
from itertools import combinations, product
import sys,time
if not __debug__:
    raise SystemExit("Use Python without -O.")
if len(sys.argv) != 2 or not sys.argv[1].isdecimal() or int(sys.argv[1]) < 5:
    raise SystemExit("Usage: python verify_exact.py MAX_CAPACITY  (integer >= 5)")
N=int(sys.argv[1]);stats=Counter();start=time.monotonic()
for c in combinations(range(N,0,-1),4):
    A,B,C,D=c
    S=sum(c)
    rows=defaultdict(list)
    for x in product(*(range(v+1) for v in c)):
        y=sorted((v-w for v,w in zip(c,x)),reverse=True)
        rows[sum(x)].append((x,sum(t>0 for t in x),y[:3]))
    for e in range(N+1):
      for positive in [0,1]:
        if not 1<=e+positive<=N:continue
        table={}
        for f in range(N+1):
          for h,X in rows.items():
            for qpos in [0,1]:
                if f+qpos>N or not f+qpos: continue
                allowed=3-positive-qpos
                groups=[{} for _ in c]
                lo,hi=3*N+1,0
                for x,n,y in X:
                    V=sum(sorted((*y,e,f))[-3:]) if n<=allowed else 0
                    lo=min(lo,V);hi=max(hi,V)
                    for i,val in enumerate(x):
                        g=groups[i]
                        a,b=g.get(val,(V,V))
                        if V<a:g[val]=V,b
                        elif V>b:g[val]=a,V
                        else:g[val]=a,b
                active=(1<<hi)-(1<<lo)
                options=[]
                for g in groups:
                    ok=active
                    for a,b in g.values():ok&=~((1<<b)-(1<<a))
                    options.append(ok)
                assert sum(options)==(options[0]|options[1]|options[2]|options[3])
                table[h,f,qpos]=active^sum(options),options
        for J in range(1,N+1):
          if J in c:continue
          for T in range(1,J+S):
            live=(1<<(3*N))-1;uses=[0]*4
            for q in range(min(J,T),max(-1,T-S-1),-1):
                reject,opts=table[T-q,J-q,int(q>0)]
                live&=~reject
                if not positive and q>0:
                    for i,m in enumerate(opts):
                        for k,u in enumerate(uses):
                            if k!=i and live&m&u:stats['partial_overlap']+=1
                for i,m in enumerate(opts):uses[i]|=m
                if q==1 and not positive:
                    for i,j in combinations(range(4),2):assert not live&uses[i]&uses[j],(c,e,J,T,uses,live)
                    stats['zero_positive_subtrees']+=1
            stats['settings']+=1
            for cut in combinations(uses,3):
                mask=live&cut[0]&cut[1]&cut[2]
                while mask:
                    bit=mask&-mask;mask-=bit;V=bit.bit_length()
                    assert positive and J>A and T>A+B,(c,J,T,e,positive,V)
                    for i in (0,1):
                        q=T-c[i]
                        assert 1<=q<=J
                        y=[v if l!=i else 0 for l,v in enumerate(c)]+[e,J-q]
                        assert y[5]+sum(sorted(y[:5])[-2:])>=V
                        if i==1:assert y[5]+A+max(e,C,D)>=V
                    stats['positive_witness_triples']+=1
    print(c,dict(stats),round(time.monotonic()-start,2),flush=True)
if N == 8:
    assert stats['settings'] == 96320 and stats['zero_positive_subtrees'] == 42280
    assert stats['positive_witness_triples'] == 14
print("PASS")
