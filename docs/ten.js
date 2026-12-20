/* The post-office puzzle. An exact ten-column solver.
   A table is represented by its first row. Unit transfers connect the
   completions of any truthful partial answer, so a fixed second list must
   meet every still-possible decision-changing pair. */
'use strict';
function tenColumns(){
  const totals=[6,6,5,5,3,2,2,1,1,1],letters='ABCDEFGHIJ',R=11,threshold=[11,15],full=1023;
  const at=(mask,i)=>!!(mask&(1<<i)),total=a=>a.reduce((s,n)=>s+n,0);
  const cols=Array.from({length:full+1},(_,mask)=>totals.flatMap((_,j)=>at(mask,j)?[j]:[]));
  const order=cols.map((_,i)=>i).sort((a,b)=>cols[a].length-cols[b].length||a-b);
  const size=m=>cols[m].length;
  const complement=x=>x.map((v,i)=>totals[i]-v);
  const three=x=>total(x.slice().sort((a,b)=>b-a).slice(0,3));
  const score=x=>[three(x),three(complement(x))];
  const pass=x=>three(x)>=11&&three(complement(x))>=15;
  const rows=[],yes=[];
  function enumerate(row,left){
    if(row.length===10){
      if(left===0){rows.push(row);if(pass(row))yes.push(row)}
      return;
    }
    for(let v=0;v<=Math.min(left,totals[row.length]);v++)enumerate([...row,v],left-v);
  }
  enumerate([],R);
  const edges=yes.map(x=>{
    const witnesses=new Map();
    for(let i=0;i<10;i++){
      if(!x[i])continue;
      for(let j=0;j<10;j++){
        if(i===j||x[j]===totals[j])continue;
        const y=x.slice();y[i]--;y[j]++;
        const diff=(1<<i)|(1<<j);
        if(!pass(y)&&!witnesses.has(diff))witnesses.set(diff,{x,y,i,j,diff});
      }
    }
    return [...witnesses.values()];
  });
  // Sort lists by size. If two lists have equal size, prefer the one
  // with the earlier most-significant bit for a reproducible display.
  const plans=Array(full+1);
  const valid=mask=>Number.isInteger(mask)&&mask>=0&&mask<=full;
  function plan(first){
    if(!valid(first))throw RangeError('Invalid first list');
    if(plans[first])return plans[first];
    // A reply class containing only failing tables costs zero further
    // questions. The maximum exists among the classes with a passing row.
    const replies=new Map();
    yes.forEach((x,r)=>{
      const key=cols[first].map(i=>x[i]).join(',');
      if(!replies.has(key))replies.set(key,{answers:x,edges:new Map(),passes:0});
      const g=replies.get(key);
      g.passes++;
      for(const w of edges[r])if(!(w.diff&first))g.edges.set(w.diff,w);
    });
    let worst=null;
    for(const g of replies.values()){
      const pairs=[...g.edges.keys()];
      const second=order.find(m=>!(m&first)&&pairs.every(d=>m&d));
      const cost=size(first)+size(second);
      if(!worst||cost>worst.cost||cost===worst.cost&&g.edges.size>worst.witnesses.length)
        worst={first,second,cost,answers:g.answers,witnesses:[...g.edges.values()],passes:g.passes};
    }
    // Expose only positions that have actually been requested.
    worst.answers=worst.answers.map((n,i)=>at(first,i)?n:null);
    plans[first]=worst;return worst;
  }
  function mismatch(first,second){
    if(!valid(second)||(first&second))throw RangeError('Invalid follow-up');
    return plan(first).witnesses.find(w=>!(w.diff&second))||null;
  }
  // Read only the queried entries, including on an early rejection.
  function sequential(x){
    const route=[];
    function ask(i){route.push(i);return x[i]}
    const e=ask(4);
    let result=false,branch='';
    if(e>0){
      const a=ask(0),b=ask(1),f=ask(5),g=ask(6);
      result=e===3&&a+b===6&&a*b===0&&f+g===2&&f*g===0;
      branch='outer';
    }else{
      const c=ask(2),d=ask(3);
      if(c+d===10){
        const a=ask(0),b=ask(1);
        result=a+b===0;branch='ten';
      }else if(c+d===9){
        const f=ask(5),g=ask(6);
        result=f===2||g===2;branch='nine';
      }else branch='early';
    }
    return {route,result,branch};
  }
  const examples=[
    [0,0,5,5,0,0,0,1,0,0],
    [0,0,4,5,0,2,0,0,0,0],
    [0,6,0,0,3,0,2,0,0,0],
    [1,0,5,5,0,0,0,0,0,0],
    [0,0,4,5,0,1,1,0,0,0],
    [0,0,3,5,0,2,1,0,0,0]
  ];
  const data=row=>{
    if(!Array.isArray(row)||row.length!==10||!row.every((v,i)=>Number.isInteger(v)&&v>=0&&v<=totals[i])||total(row)!==R)
      throw RangeError('Invalid row');
    return {x:row,y:complement(row),peaks:score(row),passes:pass(row)};
  };
  return {totals,letters,R,threshold,rows,yes,edges,cols,order,at,size,data,plan,mismatch,sequential,examples};
}
if(typeof module!=='undefined'&&module.exports)module.exports=tenColumns;
