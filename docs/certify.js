/* Exact retrospective evidence for two rows of twelve integer counts.
   Only the threshold product can exceed the safe-integer range. */
'use strict';
const Evidence = (()=>{
  const indices=Array.from({length:12},(_,i)=>i);
  const ALL=4095;
  const sizes=Uint8Array.from({length:ALL+1},(_,k)=>k.toString(2).replaceAll('0','').length);
  const sum=a=>a.reduce((s,x)=>s+x,0);
  const peak=(a,h)=>sum([...a].sort((x,y)=>y-x).slice(0,h));
  const members=mask=>indices.filter(i=>mask&(1<<i)).map(i=>i+1);
  function validTable(t){
    return Array.isArray(t)&&t.length===2&&t.every(r=>Array.isArray(r)&&r.length===12&&
       r.every(v=>Number.isSafeInteger(v)&&v>=0&&v<=1e12)&&sum(r)>0);
  }
  function normalize(data){
    if(!data||typeof data!=='object'||Array.isArray(data))throw Error('format');
    const {baseline,current,h=2,known=[]}=data;
    if(!validTable(baseline)||!validTable(current))throw Error('table');
    if(!Number.isInteger(h)||h<1||h>12)throw Error('h');
    if(!Array.isArray(known)||known.length>12||known.some(v=>!Number.isInteger(v)||v<1||v>12)||
        new Set(known).size!==known.length)throw Error('known');
    if(Object.keys(data).some(k=>!['baseline','current','known','h'].includes(k)))throw Error('fields');
    return {baseline,current,h,known};
  }
  function analyze(input){
    const {baseline,current,h}=normalize(input);
    const total=current.map(sum),limit=indices.map(i=>current[0][i]+current[1][i]);
    const caps=baseline.map((row,k)=>Number(BigInt(total[k])*BigInt(peak(row,h))/BigInt(sum(row))));
    const observed=current.map(row=>peak(row,h));
    const order=indices.slice().sort((a,b)=>limit[a]-limit[b]);
    function lower(g,mask){
      let mass=total[g];
      const row=current[g].slice(),free=[];
      for(const i of order){
        if(mask&(1<<i))mass-=row[i];
        else free.push(i);
      }
      for(let j=0;j<free.length;j++){
        const slots=free.length-j,base=Math.floor(mass/slots);
        if(limit[free[j]]<=base){
          row[free[j]]=limit[free[j]];
          mass-=limit[free[j]];
        }else{
          const r=mass%slots;
          // The stable capacity order also breaks remainder ties as in questions.py.
          for(let l=j;l<free.length;l++)row[free[l]]=base+(l-j<r?1:0);
          break;
        }
      }
      return row;
    }
    function counterexample(g,mask){
      const row=lower(g,mask);
      if(peak(row,h)>caps[g])return null;
      const other=row.map((v,i)=>limit[i]-v);
      return g===0?[row,other]:[other,row];
    }
    const floors=[new Float64Array(4096),new Float64Array(4096)],suffices=new Uint8Array(4096);
    const counts=new Uint16Array(13),answers=[],minimal=[];
    for(let mask=0;mask<=ALL;mask++){
      for(const g of [0,1])floors[g][mask]=peak(lower(g,mask),h);
      if(floors[0][mask]>caps[0]&&floors[1][mask]>caps[1]){
        suffices[mask]=1;
        counts[sizes[mask]]++;
        answers.push(mask);
        if(indices.every(i=>!(mask&(1<<i))||!suffices[mask^(1<<i)]))minimal.push(mask);
      }
    }
    minimal.sort((a,b)=>sizes[a]-sizes[b]||a-b);
    function extra(mask){
      if(suffices[mask])return [0];
      let size=13,more=[];
      for(const m of minimal){
        const left=m&~mask,n=sizes[left];
        if(n<size){size=n;more=[]}
        if(n===size)more.push(left);
      }
      return [...new Set(more)];
    }
    return {baseline,current,h,total,limit,caps,observed,floors,suffices,answers,counts,minimal,extra,counterexample};
  }
  function decode(raw){
    // Keep the local input format exact. Reject fractions, exponents, escapes
    // or duplicate keys before parsing. JSON.parse would round some decimals.
    if(typeof raw!=='string'||raw.length>16384||/[^\d\[\]\{\}:,\s"a-z]/.test(raw))throw Error('format');
    const keys=[...raw.matchAll(/"([a-z]+)"\s*:/g)].map(r=>r[1]);
    if(new Set(keys).size!==keys.length)throw Error('fields');
    if(/[0-9]e/i.test(raw))throw Error('format');
    return normalize(JSON.parse(raw));
  }
  return {analyze,decode,members,sizes,peak,sum,indices,ALL};
})();
if(typeof module!=='undefined'&&module.exports)module.exports=Evidence;
