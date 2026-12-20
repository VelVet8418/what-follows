"""Compare the browser certificate engine with the Python solver using Node 18+.

Uses the static atlas and anonymous edge cases. All checks run offline.
"""
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tourism.questions import Audit


def verify(test, info):
    if not test:
        raise AssertionError(info)


def cases():
    js=(ROOT/'docs/assets/atlas.js').read_text(encoding='utf8')
    archive=json.loads(js.removeprefix('window.ATLAS=').strip().removesuffix(';'))
    for i,(geo,year,changes) in enumerate(archive['pairs']):
        a,b,c=changes[0]
        if a<0<min(b,c) or i in (0,296,891):
            rows=archive['places'][geo]['nights']
            for h in ([1,2,3,12] if geo=='DEC0' else [2]):
                yield dict(baseline=rows[str(year)],current=rows[str(year+1)],h=h)
    # Zeros, ties, counts whose products exceed the safe-integer limit in JS.
    yield dict(baseline=[[1]*12]*2,current=[[0,3,0,1]*3,[1,0,0,2]*3],h=4)
    u=10**12
    yield dict(baseline=[[u-1,u-2]*6,[u,2,u-3]*4],
               current=[[u,u-2,0]*4,[u,1,2,u-1]*3],h=2)


JS = r"""
const e=require('./docs/certify.js');
const input=JSON.parse(require('fs').readFileSync(0,'utf8'));
const all=input.map(x=>{
  const a=e.analyze(e.decode(JSON.stringify(x)));
  return {
    caps:a.caps, counts:Array.from(a.counts), minimal:a.minimal.map(e.members),
    rows:Array.from(a.suffices,(v,m)=>[a.floors[0][m],a.floors[1][m],v]),
    probes:[0,1,4,32,64,96,224,343,4030,4094,4095].map(mask=>[
      mask,a.extra(mask).map(e.members),[0,1].map(g=>a.counterexample(g,mask))
    ])
  };
});
const valid=JSON.stringify(input[0]);
const test=[{},null,false,{...input[0],h:15},{...input[0],h:true},{...input[0],known:[1,1]},
{...input[0],known:[-2]},{...input[0],org:'other'},{...input[0],current:[[1,2],[3,4]]}].map(x=>JSON.stringify(x));
for (const text of [...test, valid.replace('"h":2','"h":2.00000000000000001'),
   '{"h":1,'+valid.slice(1),valid.replace('"h":2','"h":20e-1')]){
  let rejected=false;
  try{e.decode(text)}catch{rejected=true}
  if(!rejected)throw Error('Should reject: '+text.slice(0,24));
}
console.log(JSON.stringify(all));
"""


def main():
    inputs=list(cases())
    # Invalid input probes expect h=2 on the first case.
    inputs.sort(key=lambda x:x['h']!=2)
    result=subprocess.run(['node','-e',JS],input=json.dumps(inputs),text=True,
                          stdout=subprocess.PIPE,cwd=ROOT,check=True)
    browser=json.loads(result.stdout)
    for index,(d,b) in enumerate(zip(inputs,browser,strict=True)):
        audit=Audit(**d)
        verify(b['caps']==list(audit.caps.values()),(index,'caps'))
        ok=set()
        minimal=set()
        counts=[0]*13
        for mask in range(4096):
            chosen=tuple(j+1 for j in range(12) if (mask>>j)&1)
            lo=audit.minimum_counts(chosen)
            passes=all(lo[g]>audit.caps[g] for g in (1,2))
            verify(b['rows'][mask]==[lo[1],lo[2],int(passes)],(index,mask,lo))
            if passes:
                ok.add(mask)
                counts[len(chosen)]+=1
                if all(mask^(1<<(j-1)) not in ok for j in chosen):
                    minimal.add(chosen)
        verify(b['counts']==counts and set(map(tuple,b['minimal']))==minimal,(index,'sets'))
        for mask,extra,witness in b['probes']:
            seen=[j+1 for j in range(12) if (mask>>j)&1]
            verify(set(map(tuple,extra))==set(audit.minimum_questions(seen)),(index,'extra',mask))
            for g,rows in enumerate(witness,1):
                truth=audit.counterexample(g,seen)
                verify((rows is None and truth is None) or
                       (rows is not None and tuple(map(tuple,rows))==truth),(index,g,'witness',mask))
        if audit.caps=={1:443043,2:137871}:
            verify(len(ok)==515 and len(minimal)==4 and
                   all((m in ok)==(m&224==224 or m.bit_count()>=11) for m in range(4096)),
                   'Saarland classification')
    print(f'Agreed on {len(inputs)} inputs and {len(inputs)*4096:,} disclosure sets.')


if __name__=='__main__':
    main()
