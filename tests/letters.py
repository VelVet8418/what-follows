"""Independent exhaustive oracle using table projections, no conflict masks."""
import json,subprocess
from itertools import product,combinations
from functools import cache
from pathlib import Path
source=(Path(__file__).resolve().parents[1]/'docs/letters.js').read_text(encoding='utf-8')
js=source[source.index('  const examples'):source.index('  let book,')]
js += '''
const data={};
for(const [name,example] of Object.entries(examples)){
  const {rows,plans,cols,optimum}=ledger(example);
  const entries = plans.map((plan,mask)=>[plan.cost,plan.replies.map(({group,next})=>[
    cols[mask].map(i=>group[0].x[i]).join(','),group.length,next
  ])]);
  data[name]=[rows.length,rows.filter(w=>w.pass).length,optimum,plans[0].cost,entries];
}
console.log(JSON.stringify(data));
'''
data=json.loads(subprocess.check_output(['node','-e',js]))
for name,capacity,home,rank,a,b,expected in (
    ('five',(4,3,3,2,1),5,2,5,6,[66,7,4,4]),
    ('seven',(4,3,3,2,2,1,1),6,2,6,6,[334,3,3,5]),
    ('three',(4,3,3,2,1),4,3,4,8,[48,26,4,4]),
    ('compact',(9,5,4,2,1),10,2,10,8,[174,7,2,4])):
    xs=tuple(row for row in product(*(range(c+1) for c in capacity)) if sum(row)==home)
    n=len(capacity)
    peak=lambda row:max(map(sum,combinations(row,rank)))
    votes={x:peak(x)>=a and peak(tuple(c-v for c,v in zip(capacity,x)))>=b for x in xs}
    def groups(rows,idx):
        out={}
        for row in rows:
            key=tuple(row[i] for i in idx)
            out.setdefault(key,[]).append(row)
        return out
    def decided(rows):
        return len({votes[row] for row in rows})==1
    @cache
    def depth(rows):
        if decided(rows):return 0
        return 1+min(max(depth(tuple(g)) for g in split.values())
                     for i in range(n) if len(split:=groups(rows,[i]))>1)
    def cols(m):return [i for i in range(n) if m>>i&1]
    def fixed(rows,m):
        return all(decided(g) for g in groups(rows,cols(m)).values())
    def shortest(rows):
        return next(m for m in sorted(range(1<<n),key=int.bit_count) if fixed(rows,m))
    costs=[]
    assert data[name][:4]==expected
    assert (len(xs),sum(votes.values()),depth(xs))==(*expected[:2],2 if name=='compact' else 3)
    if name=='compact':
        for x, yes in votes.items():
            A,B,C,D,_=x
            assert yes == (A==9 or (A,B)==(5,5) or (A,C)==(6,4) or (A,D)==(8,2))
    tested=0
    for m in range(1<<n):
        cost,branches=data[name][4][m]
        want=[]
        for key,rows in groups(xs,cols(m)).items():
            k=shortest(rows)
            want.append([','.join(map(str,key)),len(rows),k])
            assert not m&k
            tested+=1
        want.sort(key=lambda e:(-e[2].bit_count(),-e[1]))
        assert want==branches,(m,want,branches)
        costs.append(m.bit_count()+want[0][2].bit_count())
        assert costs[-1]==cost
    assert min(costs)==expected[2] and costs[0]==expected[3]
    print(name,len(xs),'tables',sum(votes.values()),'yes',depth(xs),'adaptive',min(costs),'two-batch',costs[0],'fixed',len(costs),'first lists',tested,'replies')
