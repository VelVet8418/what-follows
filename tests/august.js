/** Check the continuous range of integer settings and every query prefix
 * up to first-in-pair symmetry. No network or browser is needed. */
'use strict';
const assert=require('node:assert/strict');
global.window={};
require('../docs/assets/atlas.js');
const tables=window.ATLAS.places.BE34.nights;
const model=require('../docs/august-sums.js')(tables,require('../docs/both.js'));
const sum=r=>r.reduce((s,v)=>s+v,0);
const peak=r=>r.slice().sort((a,b)=>b-a).slice(0,2).reduce((a,b)=>a+b);
const rise=(row,g)=>peak(row)*sum(tables[2021][g])>peak(tables[2021][g])*sum(row);
function valid(table){
 for(const g of [0,1]){
   assert.equal(sum(table[g]),sum(tables[2022][g]));
   assert.ok(table[g].every(v=>Number.isSafeInteger(v)&&v>=0));
 }
 for(let j=0;j<12;j++)assert.equal(table[0][j]+table[1][j],tables[2022][0][j]+tables[2022][1][j]);
}
let split=0,histories=0,edges=0;
assert.deepEqual([model.needHome,model.needAbroad,model.lastForeign,model.short],[444334,353431,208283,236051]);
for(let x=0;x<=model.limit[7];x++){
 const {table,peaks,missing}=model.trySplit(x);
 valid(table);
 assert.equal(table[0][6],tables[2022][0][6]);
 assert.equal(table[0][7],x);
 for(const g of [0,1]){
   assert.equal(peaks[g],peak(table[g]));
   assert.equal(rise(table[g],g),missing[g]===0);
 }
 assert.ok(missing[0]||missing[1]);
 split++;
}
function check(a){
 const z=model.adversary(a);
 valid(z.up);valid(z.down);
 assert.ok(!rise(z.down[1],1)&&rise(z.down[0],0));
 assert.ok(rise(z.up[1],1)&&rise(z.up[0],0));
 assert.equal(peak(z.up[1]),629304);assert.equal(peak(z.down[1]),629303);
 for(const j of a)assert.equal(z.down[1][j],z.up[1][j]);
 return z;
}
// Before the tenth distinct query all replies depend only on the set of
// questions and the order within April/May and July/August. Every extension
// by one previously unseen month is tested, including when both summers hide.
const all=Array.from({length:12},(_,j)=>j);
for(let m=0;m<4096;m++){
 const S=all.filter(i=>m>>i&1);
 if(S.length>9)continue;
 let sequences=[S];
 for(const [a,b] of [[3,4],[6,7]]){
   if(S.includes(a)&&S.includes(b))sequences=sequences.concat(sequences.map(u=>u.map(j=>j===a?b:j===b?a:j)));
 }
 for(const seq of sequences){
   histories++;
   const z=check(seq);
   for(const q of all){
     if(seq.includes(q))continue;
     const zz=check([...seq,q]);
     for(const j of seq)assert.equal(z.down[1][j],zz.down[1][j]);
     edges++;
   }
 }
}
console.log({split,histories,edges});
