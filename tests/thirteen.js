/* Node 18+. Direct finite checks for the thirteen-column night mail.
   Only the optional --full pass visits all 17,181,292 feasible rows. */
'use strict';
const assert=require('node:assert/strict');
const make=require('../docs/thirteen.js');
const letters='ABCDEFGHIJKLM',available='ABCDEHIJKLM';
const sum=a=>a.reduce((s,v)=>s+v,0);
const peak=a=>sum([...a].sort((x,y)=>x-y).slice(-4));
const key=(a,list)=>{
  let id=1;
  for(let i=0;i<list.length;i++) id=8*id+a[list.charCodeAt(i)-65];
  return id;
};
const cases=[
  [1,'7766633222221',30,7621525,41,9,10,12],
  [2,'7766633222211',29,5547784,36,8,10,11],
  [3,'7766633222111',28,4011983,31,7,10,10]
];
function validate(row,limits,homeTotal,awayTotal,pass){
  const a=row.home,b=row.abroad;
  assert.equal(a.length,13);
  assert.equal(b.length,13);
  for(let i=0;i<13;i++){
    assert.ok(Number.isInteger(a[i])&&Number.isInteger(b[i])&&a[i]>=0&&b[i]>=0);
    assert.equal(a[i]+b[i],limits[i]);
  }
  assert.equal(sum(a),homeTotal);
  assert.equal(sum(b),awayTotal);
  assert.deepEqual([a[5],a[6]],[0,0]);
  assert.deepEqual(row.peaks,[peak(a),peak(b)]);
  assert.equal(peak(a)>=19&&peak(b)>=20,pass);
  assert.equal(row.pass,pass);
}

function verify([units,word,abroad,nrows,passing,d,b,f],full){
  const demo=make(units),caps=[...word].map(Number);
  assert.deepEqual(demo.totals,caps);
  assert.deepEqual(demo.costs,[d,b,f]);
  assert.equal(demo.secondTotal,abroad);
  assert.equal(demo.letters,letters);
  assert.equal(demo.free,available);
  for(const bad of ['F','G','ABCHEFG','ABCDA','123',null,'Z','abc','ABCDEHIJ',['A']]){
    assert.equal(demo.valid(bad),false);
    assert.throws(()=>demo.pair(bad),RangeError);
  }
  assert.throws(()=>demo.ledger(Array(13)),RangeError);
  assert.throws(()=>demo.follow(4,0),RangeError);
  assert.equal(demo.follow(0,0),'ABHIJKLM');
  const bySize=Array(8).fill(0);
  for(let mask=0;mask<2048;mask++){
    const list=[...available].filter((_,i)=>mask&(1<<i)).join('');
    if(list.length>7) { assert.equal(demo.valid(list),false); continue }
    const {pass,fail,from,to}=demo.pair(list);
    bySize[list.length]++;
    validate(pass,caps,19,abroad,true);
    validate(fail,caps,19,abroad,false);
    assert.notEqual(from,to);
    assert.ok(!('FG'+list).includes(letters[from])&&!('FG'+list).includes(letters[to]));
    for(let i=0;i<13;i++){
      assert.equal(fail.home[i]-pass.home[i],Number(i===to)-Number(i===from));
      assert.equal(fail.abroad[i]-pass.abroad[i],Number(i===from)-Number(i===to));
    }
    assert.equal(key(pass.home,'FG'+list),key(fail.home,'FG'+list));
  }
  assert.deepEqual(bySize,[1,11,55,165,330,462,462,330]);
  console.log('Unit columns',units,'·',sum(bySize),'second lists checked, including',bySize[7],'of length seven.');
  if(!full)return;

  // Replay all rows, including failures. Each accepted transcript must be pure.
  const fixed=letters.slice(0,f);
  const menus=Array.from({length:16},(_,i)=>{
    const questions='FG'+demo.follow(i>>2,i%4);
    assert.equal(new Set(questions).size,questions.length);
    assert.ok([...questions].every(k=>letters.includes(k))&&questions.length<=b);
    return questions;
  });
  const o=letters.slice(7,f);
  // The root and the next block determine which final block to ask.
  const routes=['ACDEBFG','ACDE'+o,'ABFGCDE','ABFG'+o];
  for(const p of routes)assert.ok(new Set(p).size===p.length&&p.length<=d);
  function route(a){
    return a[0]===0?routes[Number(a[2]+a[3]+a[4]===17)]:
        routes[2+Number(a[0]+a[1]+a[5]+a[6]===17)];
  }
  const a=Array(13).fill(0),tail=Array(14).fill(0);
  for(let i=12;i>=0;i--)tail[i]=tail[i+1]+caps[i];
  const passFixed=new Set(),passSeq=new Set(),passBatch=new Set();
  let n=0,yes=0;
  function visit(i,left,positive,collect){
    if(collect&&positive>4)return;
    if(i<13){
      for(let v=Math.max(0,left-tail[i+1]);v<=Math.min(left,caps[i]);v++){
        a[i]=v;
        visit(i+1,left-v,positive+Number(v>0),collect);
      }
      return;
    }
    // Total 19 makes the first peak test equivalent to at most four positives.
    const good=positive<=4&&peak(caps.map((v,j)=>v-a[j]))>=20;
    const first=4*a[5]+a[6];
    if(collect){
      if(good){
        passFixed.add(key(a,fixed));
        passSeq.add(key(a,route(a)));
        passBatch.add(key(a,menus[first]));
        yes++;
      }
      return;
    }
    n++;
    if(passFixed.has(key(a,fixed))!==good||
       passSeq.has(key(a,route(a)))!==good||
       passBatch.has(key(a,menus[first]))!==good)throw Error('Mixed transcript '+a.join(','));
  }
  visit(0,19,0,true);
  visit(0,19,0,false);
  assert.equal(n,nrows);
  assert.equal(yes,passing);
  console.log('Checked fixed, sequential and two-letter plans on',n,'rows, including',yes,'passing.');
}
for(const bad of [0,4,1.5,'2'])assert.throws(()=>make(bad),RangeError);
for(const setting of cases)verify(setting,process.argv.includes('--full'));
