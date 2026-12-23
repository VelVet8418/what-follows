"""Independent search over adjacent response cells, synthetic integer ledgers."""
from collections import Counter
from itertools import combinations_with_replacement,product
import sys
if not __debug__:
    raise SystemExit("Use Python without -O.")
if len(sys.argv) != 2 or not sys.argv[1].isdecimal() or int(sys.argv[1]) < 1:
    raise SystemExit("Usage: python check_jump.py MAX_CAPACITY  (positive integer)")
N=int(sys.argv[1])
stats=Counter()
def verify(a,I,z,e,q,f,grid):
    for G,XY in enumerate(grid[:-1]):
      for u in range(1,a+1):
        Bs=[i for i,k in enumerate(I) if k>=u]
        if not Bs:continue
        A=min(sum(sorted((z,q,u,*x))[-3:]) for x,y in XY)
        B=min(sum(sorted((e,f,a-u,*y))[-3:]) for x,y in XY)
        L=[(sum(sorted((z,q,u-1,*x))[-3:]),sum(sorted((e,f,a-u+1,*y))[-3:])) for x,y in grid[G+1]]
        stats['cells']+=1
        if any(h>=A and k>=B for h,k in L):continue
        stats['active']+=1
        for b in Bs:assert G<=u-2+max(0,I[b]-a)
        for U in range(A+1):
          V0=1+max((k for h,k in L if h>=U),default=-1)
          for V in range(V0,B+1):
            J=z+q+u+G-U
            if G==J: stats['I']+=1;continue
            if G==1 and J==0 and u>=2 and (z==0)!=(q==0):stats['II']+=1;continue
            assert V==sum(I)-G,(a,I,z,e,q,f,G,u,U,V)
            for b in Bs:
                assert min(k-G*(i==b) for i,k in enumerate(I))>=max(a-u+2,e+1,f+1)
            stats['III']+=1
for I in combinations_with_replacement(range(1,N+1),3):
    grid=[[] for i in range(sum(I)+1)]
    for x in product(*(range(k+1) for k in I)):
        grid[sum(x)].append((x,tuple(k-r for k,r in zip(I,x))))
    vals=[(z,e) for z in range(N+1) for e in range(N+1-z) if z+e>0]
    for (z,e),(q,f) in combinations_with_replacement(vals,2):
        for a in range(1,N+1):
            verify(a,I,z,e,q,f,grid)
    print(I,dict(stats),flush=True)
if N == 5:
    assert stats['cells'] == 921690 and sum(stats[k] for k in ('I','II','III')) == 687608
print("PASS")
