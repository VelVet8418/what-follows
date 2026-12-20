/* Standalone witnesses for BE34. Month indices start at zero.
   Only the combined totals, annual totals, baseline and actual July split
   enter the August illustration. The decision tree never sees that split. */
'use strict';
function belgiumTables(group,decision){
  const {limit,total,target,peak}=decision(group[2021],group[2022]);
  const observed=group[2022];
  const [may,jul,aug]=[4,6,7], all=limit.map((_,j)=>j);
  const needHome=target[0]-observed[0][jul],needAbroad=target[1]-limit[may];
  const lastForeign=limit[aug]-needAbroad;
  const short=needHome+needAbroad-limit[aug];
  const columns=foreign=>[limit.map((c,i)=>c-foreign[i]),foreign];

  function trySplit(x) {
    if(!Number.isInteger(x)||x<0||x>limit[aug])throw new RangeError('August allocation');
    const foreign=Array(12).fill(0);
    foreign[jul]=observed[1][jul];
    foreign[aug]=limit[aug]-x;
    foreign[may]=limit[may];
    let remaining=total[1]-foreign[jul]-foreign[aug]-foreign[may];
    const other=all.filter(j=>![may,jul,aug].includes(j));
    for(const j of other)foreign[j]=Math.floor(remaining/other.length);
    for(let r=remaining%other.length;r>0;r--)foreign[other[r-1]]++;
    const table=columns(foreign);
    return {table,peaks:table.map(peak),missing:[Math.max(0,needHome-x),Math.max(0,x-lastForeign)]};
  }
  function adversary(asked) {
    if(new Set(asked).size!==asked.length || asked.length>10 || asked.some(x=>!all.includes(x)))
      throw new RangeError('Choose up to ten distinct months');
    const high=asked.find(j=>j===jul||j===aug)??jul;
    const low=high===jul?aug:jul;
    const spring=asked.find(j=>j===3||j===may)??3;
    const hidden=all.filter(j=>!asked.includes(j));
    const eligible=j=>j!==low&&j!==spring&&j!==high;
    let backup=hidden.find(eligible);
    if(backup===undefined)backup=asked.at(-1);
    const receive=hidden.includes(high)?high:backup;
    const donor=hidden.includes(high)?low:hidden.find(j=>j!==backup);
    if(!eligible(backup)||asked.includes(receive)||asked.includes(donor))throw Error('Hidden pair');
    const down=Array(12).fill(66000);
    down[low]=down[spring]=17933;
    down[high]=549303;
    down[backup]=80000;
    const up=down.slice();
    up[receive]++;up[donor]--;
    return {asked,down:columns(down),up:columns(up),receive,donor};
  }
  return {limit,total,target,observed,needHome,needAbroad,lastForeign,short,trySplit,adversary};
}
if(typeof module!=='undefined'&&module.exports)module.exports=belgiumTables;
