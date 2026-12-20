/** Independent checks of every selected mathematical witness, and evidence
 * lengths against the project CSV exported by Python. Run with Node 18+.
 */
'use strict';
const check=require('node:assert/strict');
global.window={};
require('../docs/assets/atlas.js');
require('../docs/assets/portfolio.js');
const decide=require('../docs/both.js');
const sum=a=>a.reduce((u,v)=>u+v,0);
function best(row){
 let score=0;
 for(let i=0;i<12;i++)for(let j=0;j<i;j++)score=Math.max(score,row[i]+row[j]);
 return score;
}
const sizes=new Uint8Array(4096);
for(let i=1;i<=4095;i++)sizes[i]=sizes[i>>1]+i%2;
let masks=0,witnesses=0,checks=0;
function compareWitness(o,raw,mask,r){
 function checkTable(table){
   witnesses++;
   check.deepEqual(table.map(sum),o.total);
   for(let m=0;m<12;m++){
     const x=table[0][m],y=table[1][m];
     check.ok([x,y].every(n=>Number.isSafeInteger(n)&&n>=0));
     check.equal(x+y,o.limit[m]);
     if(mask>>m&1)check.equal(x,raw[0][m]);
   }
   return table.map((row,g)=>best(row)>=o.target[g]);
 }
 check.equal(!!r.both, r.verdict!=='no');
 check.equal(!!r.fail, r.verdict!=='yes');
 if(r.both)check.deepEqual(checkTable(r.both),[true,true]);
 if(r.fail)check.ok(!checkTable(r.fail).every(Boolean));
 for(const g of [0,1]){
   check.equal(!!r.solo[g],r.can[g]);
   if(r.solo[g])check.ok(checkTable(r.solo[g])[g]);
 }
}
function exhaustive(){
 // Allow zero-capacity months, coincident peaks and tied thresholds.
 const starts=[[3,2,2,1,1],[6,3,1,0,0],[2,2,2,2,2],[1,1,0,0,0]];
 const capsets=[[3,3,2,2,1],[1,1,1,1,1],[4,1,0,1,2],[5,4,3,1,0]];
 const pad=a=>[...a,...Array(12-a.length).fill(0)];
 for(const caps of capsets){
   const groups=new Map();
   function fill(row){
     if(row.length<caps.length){
       for(let x=0;x<=caps[row.length];x++)fill([...row,x]);
     }else{
       const mass=sum(row);
       if(mass===0||mass===sum(caps))return;
       if(!groups.has(mass))groups.set(mass,[]);
       groups.get(mass).push([pad(row),pad(row.map((n,i)=>caps[i]-n))]);
     }
   }
   fill([]);
   for(const group of groups.values())for(const raw of group){
     for(let b=0;b<starts.length;b++){
       const o=decide([pad(starts[b]),pad(starts[(b+1)%starts.length])],raw);
       for(let m=0;m<32;m++){
         const r=o.evaluate(m);
         const options=group.filter(([x])=>x.every((z,i)=>!(m>>i&1)||z===raw[0][i]));
         const labels=options.map(rows=>rows.map((row,g)=>best(row)>=o.target[g]));
         const possible=labels.map(v=>v[0]&&v[1]);
         check.equal(r.verdict,possible.every(Boolean)?'yes':possible.some(Boolean)?'open':'no');
         check.deepEqual(r.can,[0,1].map(g=>labels.some(v=>v[g])));
         check.deepEqual(r.min,[0,1].map(g=>Math.min(...options.map(rows=>best(rows[g])))));
         compareWitness(o,raw,m,r);
         checks++;
       }
     }
   }
 }
}
exhaustive();
const full=process.argv.includes('--full');
const counts={yes:0,no:0,zero:0,eleven:0,essential:0,some:0,fixed:0};
for(const [key,stats] of Object.entries(window.PORTFOLIO.records)){
 const [id,from]=key.split('-');
 const values=window.ATLAS.places[id].nights;
 const before=values[from],raw=values[+from+1];
 const o=decide(before,raw);
 check.deepEqual(o.up,[!!stats.dom_up,!!stats.for_up]);
 const label=o.possible?'yes':'no';
 counts[label]++;
 const n=stats.C;
 if(n===0)counts.zero++;
 if(n===11)counts.eleven++;
 if(stats.F===11)counts.fixed++;
 if(stats.joint)counts.some++;
 if(stats.joint===stats.shortest)counts.essential++;
 const list=4095-stats.omit;
 check.equal(sizes[stats.example],n);
 check.equal(sizes[list],stats.F);
 for(const m of [0,stats.example,list,4095]){
   const r=o.evaluate(m);
   if(m!==0||!n)check.equal(r.verdict,label);
   else check.equal(r.verdict,'open');
   compareWitness(o,raw,m,r);
 }
 if(full){
   let c=13,single=null,shortest=0,joint=0;
   for(let m=0;m<4096;m++){
     const r=o.evaluate(m,false);
     masks++;
     if(r.verdict==='open')continue;
     check.equal(r.verdict,label);
     const k=sizes[m];
     if(k<c){c=k;shortest=joint=0}
     if(k===c){shortest++;joint+=Number(r.kind==='joint')}
     if(r.kind==='no'&&(single===null||k<single))single=k;
     if(k<=n||m%128===1)compareWitness(o,raw,m,o.evaluate(m));
   }
   check.deepEqual([c,single,shortest,joint],[n,stats.single,stats.shortest,stats.joint],key);
 }
}
check.deepEqual(counts,{yes:132,no:1004,zero:167,eleven:24,essential:81,some:143,fixed:811});
if(full)check.equal(masks,4653056);
console.log({checks,witnesses,masks,counts});
