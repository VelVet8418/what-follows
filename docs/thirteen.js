/* Synthetic thirteen-column ledgers. Capacities follow GatesExamples.lean.
   Each two-letter challenge fixes F and G at zero in the first row. */
'use strict';
function thirteenColumns(units){
  if (![1,2,3].includes(units)) throw RangeError('Choose one to three units');
  const letters='ABCDEFGHIJKLM',q=6-units;
  const totals=[7,7,6,6,6,3,3,...Array(q).fill(2),...Array(units).fill(1)];
  const sum=a=>a.reduce((s,v)=>s+v,0);
  const secondTotal=sum(totals)-19;
  const costs=[q+4,10,q+7]; // D, B2 and F = P in the theorem
  const free='ABCDEHIJKLM';
  const peak=row=>sum(row.slice().sort((a,b)=>b-a).slice(0,4));
  function ledger(home){
    if (!Array.isArray(home)||home.length!==13||
       !totals.every((max,i)=>Number.isInteger(home[i])&&home[i]>=0&&home[i]<=max)||sum(home)!==19)
      throw RangeError('Invalid allocation');
    const abroad=totals.map((v,i)=>v-home[i]);
    const peaks=[peak(home),peak(abroad)];
    return {home:home.slice(),abroad,peaks,pass:peaks[0]===19&&peaks[1]>=20};
  }
  function valid(list){
    return typeof list==='string'&&list.length<=7&&new Set(list).size===list.length&&
      [...list].every(k=>free.includes(k));
  }
  // The six unit placements and all possible single deficits at C, D or E.
  // Every candidate and its altered row get a direct check of both peak sums.
  function pair(list){
    if(!valid(list)) throw RangeError('Invalid second letter');
    const hidden=[...free].filter(k=>!list.includes(k)).map(k=>letters.indexOf(k));
    for(let j=7;j<13;j++){
      for(const deficit of [-1,2,3,4]){
        if(deficit>=0&&totals[j]<2) continue;
        const row=[0,0,6,6,6,0,0,0,0,0,0,0,0];
        row[j]=1;
        if(deficit>=0){row[deficit]--;row[j]++}
        const pass=ledger(row);
        if(!pass.pass) throw Error('Check the first ledger');
        for(const from of hidden) if(row[from]>0){
          for(const to of hidden) if(from!==to&&row[to]<totals[to]){
            const changed=row.slice();
            changed[from]--;changed[to]++;
            const fail=ledger(changed);
            if(!fail.pass) return {pass,fail,from,to};
          }
        }
      }
    }
    throw Error('No indistinguishable pair found');
  }
  function follow(f,g){
    if(![f,g].every(v=>Number.isInteger(v)&&v>=0&&v<=3)) throw RangeError('Invalid first reply');
    if(f+g===0) return 'ABHIJKLM';
    if(f+g===3) return 'AB'+letters.slice(7,7+q);
    return 'ABCDE';
  }
  return {letters,free,totals,secondTotal,costs,valid,ledger,pair,follow};
}
if(typeof module!=='undefined'&&module.exports)module.exports=thirteenColumns;
