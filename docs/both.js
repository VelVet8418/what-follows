/* Test the information in a fixed set of truthful disclosures. Inputs, two
   residence rows of 12 months. Only the annual totals, capacities and answers
   at revealed positions enter the construction of any alternative table. */
'use strict';
function peakDecision(baseline, current) {
  const sum=a=>a.reduce((s,v)=>s+v,0);
  function peak(row){
    let first=0,second=0;
    for(const n of row){
      if(n>=first){second=first;first=n}
      else if(n>second)second=n;
    }
    return first+second;
  }
  const valid=r=>Array.isArray(r)&&r.length===12&&r.every(n=>Number.isSafeInteger(n)&&n>=0&&n<=1e12)&&sum(r)>0;
  for(const table of [baseline,current]){
    if(!Array.isArray(table)||table.length!==2||!table.every(valid))throw Error('Two positive annual rows are required');
  }
  const total=current.map(sum), limit=current[0].map((x,j)=>x+current[1][j]);
  const target=baseline.map((r,g)=>Number(BigInt(peak(r))*BigInt(total[g])/BigInt(sum(r)))+1);
  const order=Array.from({length:12},(_,j)=>j).sort((j,k)=>limit[k]-limit[j]||j-k);
  const observed=current.map(peak);
  const up=observed.map((n,g)=>n>=target[g]);
  const possible=up.every(Boolean);

  function evaluate(mask,examples=true){
    if(!Number.isInteger(mask)||mask<0||mask>4095)throw Error('Unknown disclosure set');
    const free=[],left=total.slice(),known=[[],[]];
    for(const j of order){
      if(mask&(1<<j)){
        for(const g of [0,1]){
          const v=current[g][j];
          left[g]-=v;
          known[g].push(v);
        }
      }else free.push(j);
    }
    // Lower each row separately by balancing free positions, filling the
    // smallest capacities first. The two minima may require different tables.
    function minimum(g){
      const row=current[g].slice();
      let r=left[g];
      for(let k=free.length;k>0;k--){
        const j=free[k-1],v=Math.floor(r/k);
        if(limit[j]<=v){r-=limit[j];row[j]=limit[j];continue}
        const extra=r%k;
        for(let i=0;i<k;i++)row[free[i]]=v+Number(i<extra);
        break;
      }
      return row;
    }
    const floors=[minimum(0),minimum(1)],min=floors.map(peak);
    const fixedYes=min.every((n,g)=>n>=target[g]);
    // At most four hidden positions are used in two pairs. Replacing any
    // smaller capacity by an unused larger one preserves all three cuts.
    const largest=free.slice(0,4);
    function claims(g){
      const knownTop=peak(known[g]);
      if(knownTop>=target[g])return [{need:0,idx:[]}];
      const choices=[],one=target[g]-Math.max(0,...known[g]);
      for(let k=0;k<largest.length;k++){
        const j=largest[k];
        if(one<=left[g]&&one<=limit[j])choices.push({need:one,idx:[j]});
        if(target[g]<=left[g]){
          for(let m=k+1;m<largest.length;m++){
            const l=largest[m];
            if(limit[j]+limit[l]>=target[g])choices.push({need:target[g],idx:[j,l]});
          }
        }
      }
      return choices;
    }
    const choices=[claims(0),claims(1)],can=choices.map(c=>!!c.length);
    let joint=null;
    search:for(const a of choices[0])for(const b of choices[1]){
      let capacity=0;
      for(const j of a.idx)capacity+=limit[j];
      for(const j of b.idx)if(!a.idx.includes(j))capacity+=limit[j];
      if(a.need+b.need<=capacity){joint=[a,b];break search}
    }
    // Allocate each exclusive part before the overlap. Any remaining mass
    // fills unreserved slots in capacity order and cannot undo a lower bound.
    function allocate(pair){
      const slack=limit.slice(),balance=left.slice();
      const rows=current.map(r=>r.map((v,j)=>mask&(1<<j)?v:0));
      function give(g,j,n){
        const v=Math.min(slack[j],n,balance[g]);
        rows[g][j]+=v;slack[j]-=v;balance[g]-=v;
        return v;
      }
      const need=pair.map(p=>p.need);
      for(const shared of [false,true])for(const g of [0,1]){
        for(const j of pair[g].idx)if(pair[1-g].idx.includes(j)===shared)
          need[g]-=give(g,j,need[g]);
      }
      if(need[0]||need[1])throw Error('Joint allocation');
      for(const j of free){
        give(0,j,balance[0]);give(1,j,balance[1]);
      }
      if(balance[0]||balance[1])throw Error('Annual totals');
      return rows;
    }
    const verdict=fixedYes?'yes':joint?'open':'no';
    const kind=verdict==='no'&&can[0]&&can[1]?'joint':verdict;
    const result={verdict,kind,min,can};
    if(examples){
      const any={need:0,idx:[]};
      result.both=joint?allocate(joint):null;
      result.solo=choices.map((opts,g)=>opts.length?allocate(g?[any,opts[0]]:[opts[0],any]):null);
      const g=min.findIndex((n,r)=>n<target[r]);
      const row=floors[g],other=row&&row.map((v,k)=>limit[k]-v);
      result.fail=g<0?null:(g?[other,row]:[row,other]);
    }
    return result;
  }
  return {total,limit,target,observed,up,possible,peak,evaluate};
}
if(typeof module!=='undefined' && module.exports)module.exports=peakDecision;
