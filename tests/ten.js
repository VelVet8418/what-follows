/* Separate exhaustive check. Compare all pass/fail pairs, without assuming
   that neighboring tables with a unit difference suffice. */
'use strict';
const assert=require('node:assert/strict');
const game=require('../docs/ten.js')();
const n=10,c=[6,6,5,5,3,2,2,1,1,1],all=1023,seen=new Set(),yes=[],no=[];
function peak(a){
  let high=-1;
  for(let i=0;i<n;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++)high=Math.max(high,a[i]+a[j]+a[k]);
  return high;
}
function vote(a){
  return peak(a)>=11&&peak(c.map((v,i)=>v-a[i]))>=15;
}
const hist=new Map(),add=(map,k)=>map.set(k,(map.get(k)||0)+1);
let depth=0;
for(const a of game.rows){
  assert.equal(a.length,n);
  assert.equal(a.reduce((s,v)=>s+v),11);
  assert(a.every((v,i)=>v>=0&&v<=c[i]&&Number.isInteger(v)));
  seen.add(a.join(''));
  const read=[];
  const {result,route}=game.sequential(new Proxy(a,{get(target,i){
    if(/^\d+$/.test(i))read.push(Number(i));return target[i];
  }}));
  assert.deepEqual(read,route);assert.equal(new Set(route).size,route.length);
  depth=Math.max(depth,route.length);
  assert.equal(vote(a),result);
  (result?yes:no).push(a);
  add(hist,route.length);
}
// Count the coefficient of z^11 in the product of ten finite geometric sums.
let counts=[1,...Array(11).fill(0)];
for(const cap of c)counts=counts.map((_,s)=>counts.slice(Math.max(0,s-cap),s+1).reduce((a,b)=>a+b));
assert.equal(counts[11],24452);assert.equal(seen.size,24452);
assert.equal(yes.length,13);assert.equal(depth,5);
assert.deepEqual(game.yes,yes);
for(const x of game.examples){assert(seen.has(x.join('')));assert.equal(vote(x),game.sequential(x).result)}
// bad[p][S] iff a failing row agrees with passing row p on the columns S.
const bad=yes.map(x=>{
  const flags=new Uint8Array(all+1);
  for(const y of no){
    let agree=0;
    for(let i=0;i<n;i++)if(x[i]===y[i])agree|=1<<i;
    flags[agree]=1;
  }
  for(let b=1;b<=all;b*=2)for(let m=0;m<=all;m++)if(m&b)flags[m^b]|=flags[m];
  return flags;
});
const count=m=>m.toString(2).replaceAll('0','').length;
let optimal=n,firstCount=0,secondCount=0,over=0,groups=0;
const byCost={};
for(let a=0;a<=all;a++){
  const project=x=>x.filter((_,i)=>a&(1<<i)).join('');
  const rows=new Map();
  yes.forEach((x,j)=>{
    const k=project(x);if(!rows.has(k))rows.set(k,[]);
    rows.get(k).push(j);
  });
  let worst=0;
  const plan=game.plan(a),key=project(plan.answers);
  assert(rows.has(key));
  for(const [k,idx] of rows){
    groups++;
    let min=11;
    for(let b=all^a;;b=(b-1)&(all^a)){
      const ambiguous=idx.some(i=>bad[i][a|b]);
      if(!ambiguous)min=Math.min(min,count(b));
      if(k===key){
        const w=game.mismatch(a,b);
        assert.equal(Boolean(w),ambiguous);secondCount++;
        if(w){
          assert(game.data(w.x).passes&&!game.data(w.y).passes);
          assert(seen.has(w.x.join(''))&&seen.has(w.y.join('')));
          assert.equal(project(w.x),key);
          assert.equal((a|b)&w.diff,0);
          assert.equal(w.x[w.i],w.y[w.i]+1);
          assert.equal(w.x[w.j]+1,w.y[w.j]);
          assert(w.x.every((v,i)=>i===w.i||i===w.j||v===w.y[i]));
        }
      }
      if(!b)break;
    }
    if(k===key)assert.equal(min,count(plan.second));
    worst=Math.max(worst,min);
  }
  assert.equal(plan.cost,worst+count(a));
  assert.equal(game.mismatch(a,plan.second),null);
  optimal=Math.min(optimal,plan.cost);
  if(count(a)<=6){firstCount++;if(plan.cost>6)over++}
  byCost[plan.cost]=(byCost[plan.cost]||0)+1;
}
assert.equal(game.plan(0).cost,7);assert.equal(game.plan(127).cost,7);
assert.equal(optimal,7);assert.equal(firstCount,848);assert.equal(over,848);assert.equal(secondCount,59049);
assert.throws(()=>game.plan(-1));assert.throws(()=>game.mismatch(6,2));
console.log({feasible:seen.size,passing:yes.length,depth,steps:Object.fromEntries(hist),firstCount,over,secondCount,groups,byCost});
