'use strict';
const capacity=[4,3,3,2,2,1,1],cols=[0,1,2,3,4,5,6],letters='ABCDEFG';
const tableaux=[];
const pick2=row=>row.slice().sort((a,b)=>b-a).slice(0,2).reduce((a,b)=>a+b,0);
function enumerate(x,total){
  const i=x.length;
  if(i<7){
    for(let v=0;v<=Math.min(total,capacity[i]);v++)enumerate([...x,v],total-v);
  }else if(!total){
    const y=x.map((v,k)=>capacity[k]-v);
    tableaux.push({x,y,pass:pick2(x)>=6&&pick2(y)>=6,id:tableaux.length});
  }
}
enumerate([],6);
const yes=tableaux.filter(w=>w.pass),no=tableaux.filter(w=>!w.pass);
function split(list,i){
  const groups=Array.from({length:capacity[i]+1},()=>[]);
  for(const w of list)groups[w.x[i]].push(w);
  return groups.filter(group=>group.length);
}
const memoized=new Map();
// Previously revealed columns have a single value in a node and need no special mask.
function solve(list){
  if(list.every(v=>v.pass===list[0].pass))return {d:0,opts:[]};
  const key=list.map(v=>v.id).join(',');
  if(memoized.has(key))return memoized.get(key);
  let d=Infinity,opts=[];
  for(const j of cols){
    const branches=split(list,j);
    if(branches.length<=1)continue;
    const cost=1+Math.max(...branches.map(a=>solve(a).d));
    if(cost<d){opts=[];d=cost}
    if(cost===d)opts.push(j);
  }
  const info={d,opts};memoized.set(key,info);return info;
}
const agree=(p,q,indices)=>indices.every(i=>p.x[i]===q.x[i]);
function clash(indices){
  for(const a of yes){
    const b=no.find(r=>agree(a,r,indices));
    if(b)return [a,b];
  }
  return [];
}
const fixedOrders=Array.from({length:128},(_,s)=>cols.filter(i=>s&(1<<i))).filter(arr=>!clash(arr).length).sort((a,b)=>a.length-b.length);
const opt=solve(tableaux);
if(tableaux.length!==334||yes.length!==3||opt.d!==3||opt.opts.join()!=='0'||fixedOrders[0].length!==5)throw Error('Seven-month model changed');
let mode='tree',turns=[],asked=[],remaining=tableaux,cursor=0,pending=null;
const examples=[yes[1],yes[0],no.find(w=>w.x[0]===4&&w.x[5]===1&&w.x[6]===1),yes[2]];
const buttons=cols.map(i=>{
  const b=textNode('button','','case');b.onclick=()=>press(i);$('#columns').append(b);return b;
});
function reveal(i,group){
  turns.push({i,answer:group[0].x[i],previous:remaining});
  remaining=group;pending=null;display();
}
function press(i){
  if(mode!=='tree'){
    asked=asked.includes(i)?asked.filter(j=>j!==i):[...asked,i];display();return;
  }
  const branches=split(remaining,i);
  if($('#reply').value==='manual'){
    pending=i;display();
    const el=$('#branch');el.hidden=false;
    el.append(textNode('span',t('选择 '+letters[i]+' 月本国组夜数','Home count in '+letters[i])));
    branches.forEach(g=>{const btn=textNode('button',g[0].x[i]);btn.onclick=()=>reveal(i,g);el.append(btn)});
    return;
  }
  const hardest=branches.slice().sort((a,b)=>solve(b).d-solve(a).d||b.length-a.length||a[0].x[i]-b[0].x[i]);
  reveal(i,hardest[0]);
}
function clear(){
  pending=null;turns=[];asked=[];remaining=tableaux;display();
}
function proofRow(w,fixed){
  const box=textNode('div','','proof');
  const h=textNode('h3',w.pass?t('是，两组都达标','Yes, both qualify'):t('否，至少一组不够','No, one or both fail'));
  const table=document.createElement('table');
  const header=[t('月份','Month'),...letters,t('最旺两月','Top two')];
  for(const [idx,row] of [header,[t('本国','Home'),...w.x,pick2(w.x)],[t('境外','Abroad'),...w.y,pick2(w.y)]].entries()){
    const tr=document.createElement('tr');row.forEach((v,i)=>{
      const cell=textNode(!i||!idx?'th':'td',v);
      if(fixed.includes(i-1))cell.className='highlight';
      tr.append(cell);
    });table.append(tr);
  }
  const wrap=textNode('div','','stats');wrap.append(table);box.append(h,wrap);return box;
}
function showTwo(a,b,seen){
  $('#compare').replaceChildren(proofRow(a,seen),proofRow(b,seen));
}
function setStatus(message,explanation=''){
  $('#state').textContent=message;$('#extra').textContent=explanation;
}
const strings={
 tree:[t('先翻开一个月。','Open one month.'),t('点击一个月份读到回答，再决定问哪里。试着让店主在三次以内给出足够的信息。','Ask one question, then choose the next. Can you settle it in three, even against the hardest replies?')],
 fixed:[t('先选好，不能换。','Choose the whole list first.'),t('选你想看的月份，再检验这份清单。它需要对每张可能的表都管用。试试只选四个。','Choose all your months before seeing any answers. Your list has to work on every possible table. Try four.')],
 cert:[t('这一次，表就在眼前。','This time you have the table.'),t('挑几个已经知道的答案给别人看。只凭它们和合计，别人能推出和你一样的结论吗？','Which of the published answers would you show a reader? Could they reach your conclusion from just those answers and the totals?')]
};
function display(){
  const tree=mode==='tree',cert=mode==='cert';
  const chosen=tree?turns.map(r=>r.i):asked;
  const info=tree?solve(remaining):null,done=tree&&!info.d;
  const present=examples[cursor];
  $('#compare').replaceChildren();$('#branch').replaceChildren();$('#branch').hidden=true;
  $('#choice').hidden=!tree;$('#inspect').hidden=tree;$('#witness').hidden=!cert;$('#hint').disabled=done;
  $('#undo').disabled=!chosen.length&&pending===null;
  $('#prompt').textContent=strings[mode][0];$('#ruletext').textContent=strings[mode][1];
  $('#indicator').textContent=tree?t('已问 '+chosen.length+' 次',chosen.length+(chosen.length===1?' question':' questions')):t('选了 '+chosen.length+' 个月',chosen.length+' chosen');
  $$('.lamp').forEach(el=>el.classList.toggle('lit',done));
  $$('[data-play]').forEach(b=>b.setAttribute('aria-pressed',b.dataset.play===mode));
  buttons.forEach((b,i)=>{
    const opened=chosen.includes(i);
    const home=tree&&opened?turns.find(m=>m.i===i).answer:cert?present.x[i]:null;
    const foreign=home===null?null:capacity[i]-home;
    b.classList.toggle('pending',pending===i);
    b.setAttribute('aria-pressed',opened);
    b.disabled=tree&&(opened||done);
    const label=t(letters[i]+' 月合计 '+capacity[i]+' 夜','Month '+letters[i]+', total '+capacity[i]+' nights');
    b.setAttribute('aria-label',label+(home===null?'':t('，本国 '+home+'，境外 '+foreign,', home '+home+', abroad '+foreign)));
    b.replaceChildren(textNode('span',letters[i]),textNode('b',capacity[i]),textNode('i',home??(opened?'✓':'?')),textNode('i',foreign??(opened?'✓':'?')));
  });
  if(tree){
    const count=remaining.filter(w=>w.pass).length;
    const desc=t('剩下 '+remaining.length+' 张可能的表。“是”有 '+count+' 张，“否”有 '+(remaining.length-count)+' 张。',remaining.length+' compatible tables. '+count+' say yes, '+(remaining.length-count)+' say no.');
    if(done){
      const answer=count?t('可以确定，两组都达标。','Decided. Both groups qualify.'):t('可以确定，至少一组不够。','Decided. At least one group falls short.');
      setStatus(answer,desc+' '+t('用过 '+chosen.length+' 问。下方是一张与回答相符的表，金色列是你问过的。','You asked '+chosen.length+'. Here is one compatible table. Gold columns are the ones you opened.'));
      $('#compare').append(proofRow(remaining[0],chosen));
    }else{
      const next=tree&&turns.length? t('接下来若次次选对，最坏还要问 '+info.d+' 次。','With optimal choices, up to '+info.d+' more questions are needed.'):t('三个问题足够，第一问很关键。','Three can suffice. The first choice matters.');
      setStatus(desc,next);
    }
  }else if(cert){
    setStatus(present.pass?t('这张表，两组都达标。','Both groups qualify in this table.'):t('这张表，至少一组不够。','At least one group fails in this table.'),t('合计、两组全年总数和你选中的列会留给读者。','The reader keeps the monthly and annual totals, plus your chosen columns.'));
  }else{
    setStatus(t('总共 334 张表。你选的列必须把“是”和“否”分开。','Your columns must separate yes from no across all 334 tables.'));
  }
}
$('#inspect').onclick=()=>{
  const cert=mode==='cert',w=examples[cursor];
  const diff=cert?tableaux.find(x=>x.pass!==w.pass&&agree(x,w,asked)):null;
  const failing=cert?(diff?[w,diff]:[]):clash(asked);
  $('#compare').replaceChildren();
  if(failing.length){
    setStatus(t('还不够。下面两张表，选中的列完全相同。','Not enough. The two tables agree on your chosen columns.'),t('金色列是你选中的证据。每张表的月合计、两组总夜数也完全相同。','Your observations are in gold. The monthly totals and both row totals agree too.'));
    showTwo(...failing,asked);
  }else{
    const valid=cert?tableaux.filter(x=>agree(x,w,asked)):null;
    setStatus(cert?t('足够。剩下的 '+valid.length+' 张表给出同一答案。','Enough. All '+valid.length+' remaining tables give the same answer.'):t('足够。这份清单能判准全部 334 张表。','Enough. This list decides all 334 tables.'),
        cert?t('这是针对眼前这张表的证明。可以撤掉一列再试。','This certifies this particular table. Try dropping one column.'):
          asked.length===5?t('五次是事先选定的最少次数。','Five is the fixed-list minimum.'):t('还能更短。试着只保留五列。','Shorter lists exist. Try keeping just five.'));
  }
};
$('#hint').onclick=()=>{
  if(mode==='tree'){
    const best=solve(remaining);
    $('#extra').textContent=t('最优下一问可以选 '+best.opts.map(i=>letters[i]).join('、')+'。', 'Optimal next choices include '+best.opts.map(i=>letters[i]).join(', ')+'.');
  }else if(mode==='fixed')$('#extra').textContent=t('试试 A 到 E。F、G 的合计各只有 1 夜。','Try A through E. Months F and G have room for only one night each.');
  else $('#extra').textContent=t('挑两个本国组夜数非零的月份。','Choose two months with positive home counts.');
};
$('#undo').onclick=()=>{
  if(pending!==null)pending=null;
  else if(mode==='tree'&&turns.length)remaining=turns.pop().previous;
  else asked.pop();
  display();
};
$('#reset').onclick=clear;
$('#reply').onchange=()=>{pending=null;display()};
$('#witness').onclick=()=>{cursor=(cursor+1)%examples.length;clear()};
$$('[data-play]').forEach(b=>b.onclick=()=>{mode=b.dataset.play;clear()});
display();
