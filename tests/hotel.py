"""Recheck every displayed allocation, change and region example with Python and Node."""
from pathlib import Path
import json
import subprocess
from itertools import product

ROOT=Path(__file__).resolve().parents[1]
data=json.loads((ROOT/'disclosure/hotel/hilton.json').read_bytes())
js="""global.window={};
require('./docs/assets/hotel.js');
const m=require('./docs/balances.js');
console.log(JSON.stringify(m(window.HOTEL)));"""
result=json.loads(subprocess.check_output(['node','-e',js],cwd=ROOT))

def require(ok,why):
    if not ok:
        raise ValueError(why)

def deduct(year,level):
    report=data['reported'][year]
    gaps=tuple(a-b for a,b in zip(report['segment_fees'],report['consolidated']))
    # Enumerate all three entries of the amortization column.
    for a in product(*(range(n+1) for n in gaps)):
        if sum(a)!=report['amortization_deduction'] or (level and a[2]):
            continue
        e=tuple(n-i for n,i in zip(gaps,a))
        if level==2 and e[0]:
            continue
        require(sum(e)==report['elimination_deduction'],'Bridge')
        yield e,a,gaps

for level in range(3):
    years=[]
    for which,year,expected in [('past','2024',[23,23,1]),('current','2025',[540,27,1])]:
        items=result[which][level]
        rows={tuple(tuple(x[k]) for k in ('elimination','amortization','gaps')) for x in items}
        require(len(rows)==len(items)==expected[level] and rows==set(deduct(year,level)), (which,year,level))
        if which=='current':
            require(all(x['index']==1+x['elimination'][0]+27*x['elimination'][2] for x in items),'Window index')
        years.append([e for e,a,g in rows])
    deltas={tuple(y-x for x,y in zip(before,after)) for before,after in product(*years)}
    limits=[[min(col),max(col)] for col in zip(*deltas)]
    require(limits==result['limits'][level],'Changes')
    if level==0:
        require({(b,i) for _,b,i in deltas}=={(b,i) for b in range(-26,42) for i in range(20)
                 if -7<=b+i<=41},'Joint feasible region')
    require(len(deltas)==[980,49,1][level],'Distinct changes')
    print('Level',level,':',len(years[0]),'by',len(years[1]),'tables,',len(deltas),'joint changes',limits)
for key,delta in [('reference',0),('decrease',-100),('tie',0),('increase',100)]:
    entry=result['compare'][key]
    year='2024' if key=='reference' else '2025'
    rows=entry['table']
    source=data['reported'][year]
    require(len(rows)==6 and all(a>0 and b>0 and a+b==s for a,b,s in rows),key)
    require([s for a,b,s in rows]==source['consolidated'],key)
    require([sum(column) for column in zip(*rows)]==entry['totals']==source['geography']+[source['total']],key)
    require(rows[0][0]-2000==delta,key)
print('Four geographic examples checked.')
