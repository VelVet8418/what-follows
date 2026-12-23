/* Replay the browser's complete certificate, including every legal batch.
   No network, model or external packages required. SPDX-License-Identifier: MIT */
'use strict';
const assert=require('node:assert/strict');
const fs=require('node:fs');
const path=require('node:path');
const books=require('../docs/rounds-data.js');
const proof=require('../docs/rounds-core.js');
const csv=fs.readFileSync(path.join(__dirname,'../docs/rounds.csv'),'utf8').trim().split('\n').slice(1);

const sum=x=>x.reduce((a,b)=>a+b,0);
function checkRow(b,x) {
  assert.equal(sum(x),b.r);
  assert.ok(x.every((a,i)=>Number.isInteger(a) && a>=0 && a<=b.c[i]));
  function peak(v) {
    let best=0;
    for(let i=0;i<v.length;i++) for(let j=0;j<i;j++) for(let k=0;k<j;k++)
      best=Math.max(best,v[i]+v[j]+v[k]);
    return best;
  }
  const y=b.c.map((cap,i)=>cap-x[i]);
  const pass=peak(x)>=b.u && peak(y)>=b.v;
  assert.equal(proof.accepts(b,x),pass);
  return pass;
}
function signatures(b) {
  const n=b.c.length, d=n-2, nodes=new Set(), choices=[0,0,0,0,0,0,0,0];
  function visit(id) {
    if(nodes.has(id)) return;
    nodes.add(id);
    assert.ok(Number.isInteger(id) && Math.abs(id)>0 && Math.abs(id)<b.cert.length);
    const {mark,free,row}=proof.read(b,id);
    const q=free.length-2;
    assert.ok(q>=(id<0?1:0));
    assert.ok(mark.every((x,i)=>x>=-1 && x<=b.c[i]));
    const pair=proof.witness(b,id);
    assert.deepEqual(pair.map(x=>checkRow(b,x)),[true,false]);
    for (const x of pair) assert.ok(x.every((v,i)=>mark[i]<0 || v===mark[i]));
    if(q===(id<0?1:0)) {
      assert.equal(row[1],0);
      return;
    }
    for (let mask=1;mask<2**free.length;mask++) {
      const list=free.filter((_,j)=>mask & (1<<j));
      if(list.length>q) continue;
      const sub=proof.reply(b,id,list);
      assert.ok(Number.isInteger(sub) && Math.abs(sub)>0 && Math.abs(sub)<Math.abs(id));
      assert.ok(sub>0 || (id<0 && list.length===1));
      assert.equal(proof.reply(b,id,[...list].reverse()),sub);
      const known=proof.read(b,sub).mark;
      for(let i=0;i<n;i++) {
        if(list.includes(i)) assert.ok(known[i]>=0);
        else assert.equal(known[i],mark[i]);
      }
      choices[list.length]++;
      visit(sub);
    }
  }
  const initial=proof.play(b,[]);
  assert.deepEqual(initial.mark,Array(n).fill(-1));
  visit(initial.id);
  assert.equal(nodes.size,b.cert.length-1);
  assert.equal(new Set([...nodes].map(Math.abs)).size,nodes.size);
  assert.throws(()=>proof.play(b,[[0],[0]]),RangeError);
  assert.throws(()=>proof.play(b,[[0,0]]),RangeError);
  assert.throws(()=>proof.play(b,[[]]),RangeError);
  assert.throws(()=>proof.play(b,[b.c.map((_,i)=>i)]),RangeError);
  for (const order of [b.c.map((_,i)=>i),b.c.map((_,i)=>n-1-i)]) {
    const single=proof.play(b,order.slice(0,d-1).map(i=>[i]));
    const bulk=proof.play(b,[order.slice(0,d)]);
    assert.ok(single.pair && single.left===1 && single.rounds===0);
    assert.ok(bulk.pair && bulk.left===0 && bulk.rounds===d-2);
  }
  return sum(choices);
}
function strategies(b) {
  const x=[], hist=Array(b.c.length-1).fill(0);
  let serial=0, yes=0;
  function visit(m) {
    const j=x.length;
    if(j===b.c.length) {
      if(m) return;
      const row=proof.ledger(b,++serial);
      assert.deepEqual(x,row);
      const ans=checkRow(b,x);
      yes+=Number(ans);
      const {path:steps,pass}=proof.route(b,x);
      assert.equal(pass,ans);
      assert.equal(steps.length,new Set(steps).size);
      assert.ok(steps.length>0 && steps.length<hist.length);
      assert.ok(b.starts.includes(proof.letter(steps[0])));
      hist[steps.length]++;
      return;
    }
    for(let v=0;v<=Math.min(m,b.c[j]);v++) {
      x.push(v);
      visit(m-v);
      x.pop();
    }
  }
  visit(b.r);
  assert.equal(serial,b.count);
  assert.equal(yes,b.passed);
  for (const [idx,number] of b.examples.entries()) {
    const {path:steps,pass}=proof.route(b,proof.ledger(b,number));
    assert.equal(+pass,idx);
    assert.equal(steps.length,b.c.length-2);
  }
  for(const bad of [0,1.5,b.count+1,NaN]) assert.throws(()=>proof.ledger(b,bad),RangeError);
  return hist;
}
assert.deepEqual(Object.keys(books),['5','6','7','8','9']);
let total=0,pass=0,edges=0,nodes=0;
for(const b of Object.values(books)) {
  const n=b.c.length,d=n-2;
  const batches=signatures(b);
  const hist=strategies(b);
  for(let r=1;r<=d;r++) assert.equal(csv.shift().trim(),[n,b.c.join(' '),b.r,sum(b.c)-b.r,b.u,b.v,
    b.count,b.passed,d,b.starts,r,r===d?d:d+1,b.plan.length-1,b.cert.length-1].join(','));
  console.log(n,'columns | rows by cost 0..d',hist.join(' '),'| batch choices',batches);
  total+=b.count;pass+=b.passed;edges+=batches;nodes+=b.cert.length-1;
}
assert.equal(csv.length,0);
console.log('PASS:',total,'rows,',pass,'positive,',nodes,'certificate nodes,',edges,'legal batches.');
