/* Algorithms shared by the night mail and its exhaustive test.
   All ledgers are synthetic. SPDX-License-Identifier: MIT */
'use strict';

const mailProof = (() => {
  const sum = row => row.reduce((a, b) => a+b, 0);
  const letter = i => String.fromCharCode(65+i);
  const digits = (z, n, offset = 0) => Array.from({length:n}, (_, i) =>
    Math.floor(z/32**i)%32-offset);
  const second = (b, x) => x.map((a,i) => b.c[i]-a);
  const top = row => sum([...row].sort((a,b) => b-a).slice(0,3));
  const scores = (b, x) => [top(x),top(second(b,x))];
  function accepts(b, x) {
    const [u,v] = scores(b,x);
    return u>=b.u && v>=b.v;
  }
  // Keep a table of suffix coefficients for lexicographic unranking.
  const cache = new WeakMap();
  function ledger(b, serial) {
    if (!Number.isInteger(serial) || serial<1 || serial>b.count) throw RangeError('serial');
    if (!cache.has(b)) {
      const ways = Array(b.c.length+1);
      ways[b.c.length] = [1];
      for (let j=b.c.length-1; j>=0; j--) {
        ways[j] = Array.from({length:b.r+1}, (_,m) => {
          let count=0;
          for (let a=0; a<=Math.min(m,b.c[j]); a++) count+=ways[j+1][m-a]||0;
          return count;
        });
      }
      cache.set(b,ways);
    }
    const ways=cache.get(b);
    let m=b.r;
    return b.c.map((cap,i) => {
      for (let a=0; a<=Math.min(cap,m); a++) {
        const group=ways[i+1][m-a]||0;
        if (serial<=group) {m-=a; return a}
        serial-=group;
      }
      throw Error('invalid row count');
    });
  }
  function route(b, x) {
    const path=[];
    let node=b.plan.length-1;
    while (node>0) {
      const step=b.plan[node];
      const i=step[0];
      path.push(i);
      node=step[x[i]+1]||0;
    }
    return {path,pass:node===-1};
  }

  function read(b, id) {
    const n=b.c.length, row=b.cert[Math.abs(id)];
    const mark=digits(row[0],n,1);
    const free=mark.flatMap((v,j) => v<0?[j]:[]);
    const next=i => row[1+free.indexOf(i)];
    const waiting=free.filter(i => next(i)<0);
    return {row,mark,free,next,waiting};
  }
  // A negative reference needs one fewer round. A positive one rules
  // out even unrestricted sequential questions. A pair of waiting edges
  // has a separate strong witness, possibly with different replies.
  function reply(b, id, list) {
    const {row,free,next,waiting}=read(b,id);
    const q=[...new Set(list)].sort((i,j)=>i-j);
    if (!q.length || q.length!==list.length || q.length>free.length-2 ||
        q.some(i=>!free.includes(i)) || row[1]===0) throw RangeError('letter');
    if (q.length===1) return next(q[0]);
    let at=1+free.length;
    const i=q[0], j=q[1];
    let child;
    if (next(i)>0) child=read(b,next(i)).next(j);
    else if (next(j)>0) child=read(b,next(j)).next(i);
    else {
      for (let k=0; k<waiting.indexOf(i); k++) at+=waiting.length-1-k;
      at+=waiting.indexOf(j)-waiting.indexOf(i)-1;
      child=row[at];
    }
    for (const k of q.slice(2)) child=read(b,child).next(k);
    return child;
  }
  function witness(b,id) {
    let row=b.cert[Math.abs(id)];
    while (row[1]!==0) row=b.cert[Math.abs(row[1])];
    return row.slice(2).map(z=>digits(z,b.c.length));
  }
  function play(b,letters) {
    const d=b.c.length-2;
    let id=1-b.cert.length, left=d, rounds=d-1;
    for (const list of letters) {
      if (rounds===0 || list.length>left) throw RangeError('budget');
      id=reply(b,id,list);
      left-=list.length;
      rounds--;
    }
    const mark=read(b,id).mark;
    return {mark,id,left,rounds,pair:!left || !rounds ? witness(b,id):null};
  }
  return {sum,letter,digits,second,scores,accepts,ledger,route,read,reply,witness,play};
})();
if (typeof module!=='undefined') module.exports=mailProof;
