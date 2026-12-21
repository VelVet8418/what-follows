/* Six stamps, two letters. The HTML is usable as a static explanation.
   The solver and proof do not depend on the interface. */
// Keep both games on a language change. Each replay link carries only its own state.
const mailState=(()=>{
  const url=new URL(location.href);
  return function(section,values,active=true){
    const replay=new URL('six.html',location.href);
    replay.searchParams.set('lang',t('zh','en'));
    for(const [key,value] of Object.entries(values)){
      url.searchParams.delete(key);
      if(value!==null){
        url.searchParams.set(key,value);
        replay.searchParams.set(key,value);
      }
    }
    url.hash=active?section:location.hash;
    replay.hash=section;
    $('#lang').dataset.search=url.search||'?';
    if(url.href!==location.href)try{history.replaceState(null,'',url.href)}catch{}
    return replay;
  };
})();
(()=>{
 'use strict';
 const g=tenColumns(),cols=g.cols[1023],name=i=>g.letters[i];
 const label=m=>g.cols[m].map(name).join(t('、',', '))||t('空信','Blank');
 const count=n=>t(n+' 枚',n+(n===1?' stamp':' stamps'));
 const add=(tag,msg='',cls='')=>textNode(tag,msg,cls);
 const dir=(v)=>v?t('达标','Pass'):t('未达标','Fail');
 const bit=i=>1<<i;
 const go=(q)=>{q.scrollIntoView({block:'nearest'});q.focus({preventScroll:true})};
 const input=new URL(location.href),a=input.searchParams.get('first'),b=input.searchParams.get('last');
 let first=0,second=0,stage=0,pair=null;
 const stamps=Array.from({length:6},()=>add('i','1'));
 $('#stamps').append(...stamps);
 const boxes=cols.map(i=>{
   const b=add('button');
   b.append(add('span',name(i)),add('strong',String(g.totals[i])),add('span',''));
   b.onclick=()=>{
     if(stage===2||stage===1&&g.at(first,i))return;
     if(stage===0)first^=bit(i);else second^=bit(i);
     update();
   };
   $('#columns').append(b);
   return b;
 });
 function ledger(x,heading,marked=0,known=0){
   const data=g.data(x),table=add('table');
   table.createCaption().append(add('span',heading),add('b',dir(data.passes)));
   function row(section,values,cls,top=false){
     const tr=section.insertRow();tr.className=cls;
     values.forEach((v,i)=>{
       const c=add(!i||top?'th':'td',String(v));
       if(!i||top)c.scope=top?'col':'row';
       tr.append(c);
     });
   }
   row(table.createTHead(),[t('月','Month'),t('本国','Home'),t('境外','Abroad'),t('合计','Total')],'',true);
   const body=table.createTBody();
   cols.forEach(i=>row(body,[name(i),x[i],data.y[i],g.totals[i]],
     g.at(marked,i)?'flipped':g.at(known,i)?'known':''));
   const foot=table.createTFoot();
   row(foot,[t('最旺三月','Top three'),...data.peaks,'–'],'');
   row(foot,[t('至少要','Target'),11,15,'–'],'');
   return table;
 }
 function update(active=true){
   const before=stage===0,done=stage===2,used=g.size(first|second),room=6-used;
   const plan=g.plan(first);
   pair=done?g.mismatch(first,second):null;
   $('#stage').textContent=before?t('第一封信','The first letter'):done?t('两封回信','Both replies'):t('第二封信','The second letter');
   $('#spent').textContent=t('还剩 '+room+' 枚',count(room)+' left');
   stamps.forEach((s,i)=>s.classList.toggle('paid',i<used));
   $('#prompt').textContent=before?t('点一个月就贴上一枚。给下一封留几枚，由你决定。','Choose a month to spend a stamp. Save as many as you like for later.'):
     done?t('有数字的格子是店主的回信。这些回答能出自下面两本不同的账。','The numbers below are the keeper’s replies. Both ledgers further down agree with every reply.'):
     t('第一封的答复已经填好。现在把剩下想问的月份一次选完。','The first answers are filled in. This time, choose all the remaining questions at once.');
   boxes.forEach((el,i)=>{
     const paid=g.at(first|second,i),seen=done?paid:!before&&g.at(first,i);
     const value=seen?(done?pair.x[i]:plan.answers[i]):null;
     const reply=seen?value+' / '+(g.totals[i]-value):paid?'✓':'?';
     el.lastChild.textContent=reply;
     el.dataset.state=seen?'revealed':paid?'chosen':'free';
     el.disabled=done||seen||(!paid&&!room);
     el.setAttribute('aria-pressed',paid);
     el.setAttribute('aria-label',name(i)+' · '+t('合计 ','Total ')+g.totals[i]+(seen?' · '+t('本国和境外 ','Home and abroad ')+reply:''));
   });
   $('.mailrow').hidden=done;
   $('#send').textContent=before?t('寄出第一封 →','Post first letter →'):t('寄出第二封 →','Post second letter →');
   $('#suggest').textContent=before?t('试试先问 E','Start with E'):t('用完余下邮票','Use remaining stamps');
   $('#suggest').disabled=!before&&!room;
   $('#result').hidden=!done;
   const status=$('#status');
   if(before)status.textContent=t('已选 '+label(first)+'　·　不选月份也可以寄出空信。','Selected · '+label(first)+'. A blank letter is allowed.');
   else if(!done)status.textContent=t('这封回信仍然可能来自 '+plan.passes+' 本达标的账，也有不达标的可能。',plan.passes+(plan.passes===1?' passing ledger fits':' passing ledgers fit')+' this first reply. A failing ledger fits too.');
   else{
     const {x,y,i,j,diff}=pair;
     status.textContent=t('两封信花了 '+used+' 枚。回答完全一样，结论却相反。','You spent '+count(used)+'. Identical replies, opposite decisions.');
     $('#move').textContent=t('从 '+name(i)+' 向 '+name(j)+' 挪一夜本国住宿，再把一夜境外住宿换回来。你问过的月份都没动。','Move one home night from '+name(i)+' to '+name(j)+' and one foreign night back. Every queried month stays the same.');
     $('#paired').replaceChildren(ledger(x,t('账本甲','Ledger I'),diff,first|second),ledger(y,t('账本乙','Ledger II'),diff,first|second));
     const n=g.size(plan.second);
     $('#why').textContent=t('对第一封的这份答复，要保证判对所有相容的账，第二封至少要再问 '+n+' 个月。比如问 '+label(plan.second)+'。两封合计至少花 '+plan.cost+' 枚。','For this first reply a guaranteed decision takes at least '+n+' more '+(n===1?'month':'months')+'. One shortest follow-up is '+label(plan.second)+'. The two letters together need at least '+count(plan.cost)+'.');
   }
   $('#share').href=mailState('counter',{first:before?null:first,last:done?second:null},active).href;
 }
 function post(){
   stage++;update();
   if(stage===1)go(boxes.find(b=>!b.disabled)||$('#send'));
   else{
     $('#status').tabIndex=-1;$('#status').focus({preventScroll:true});
     $('#status').scrollIntoView({block:'start'});
   }
 }
 $('#send').onclick=post;
 $('#restart').onclick=()=>{stage=first=second=0;update();go(boxes[0])};
 $('#edit').onclick=()=>{stage=1;second=0;update();go(boxes.find(b=>!b.disabled)||$('#send'))};
 $('#suggest').onclick=()=>{
   if(!stage)first=16;
   else for(const i of cols)if(!g.at(first|second,i)&&g.size(first|second)<6)second|=bit(i);
   update();$('#send').focus({preventScroll:true});
 };
 $('#save').onclick=()=>{
   if(!pair)return;
   const {x,y,i,j}=pair,plan=g.plan(first);
   const one=m=>Object.fromEntries(g.cols[m].map(r=>[name(r),[x[r],g.totals[r]-x[r]]]));
   const object={status:'Synthetic teaching example',model:{totals:g.totals,home:g.R,rank:3,thresholds:g.threshold,order:g.letters,rows:['home','abroad']},
     first:one(first),second:one(second),stamps_used:g.size(first|second),
     minimum_followup_for_first_answers:g.cols[plan.second].map(name),minimum_total_for_first_answers:plan.cost,
     home_transfer:[name(i),name(j)],ledgers:[g.data(x),g.data(y)],
     replay:'https://velvet8418.github.io/what-follows/six.html?first='+first+'&last='+second+'#counter'};
   const url=URL.createObjectURL(new Blob([JSON.stringify(object,null,2)+'\n'],{type:'application/json'}));
   const link=add('a');link.href=url;link.download='two-letters-'+first+'-'+second+'.json';
   document.body.append(link);link.click();link.remove();setTimeout(()=>URL.revokeObjectURL(url),20000);
 };
 if(/^\d{1,4}$/.test(a)&&+a<=1023&&g.size(+a)<=6){
   first=+a;stage=1;
   if(/^\d{1,4}$/.test(b)&&+b<=1023&&!(first&+b)&&g.size(first|+b)<=6){second=+b;stage=2}
 }
 update(false);

 const library=$('#book');
 const collection=g.examples.slice();
 for(const [i,x] of collection.entries())library.add(new Option(t('账本 '+(i+1),'Ledger '+(i+1)),String(i)));
 let ledgerX=collection[0],step=0;
 function showStep(){
   const {route,result,branch}=g.sequential(ledgerX);
   const answered=route.slice(0,step);
   $('#route-list').replaceChildren(...Array.from({length:5},(_,k)=>{
     const li=add('li','',k<step?'read':k===step&&k<route.length?'next':'');
     li.append(add('span','0'+(k+1)));
     if(k<step)li.append(add('strong',name(route[k])),add('span',t('本国 ','Home ')+ledgerX[route[k]]));
     else if(k===step&&k<route.length)li.append(add('strong',name(route[k])),add('span',t('待问','Next')));
     else li.append(add('strong',step===route.length?'–':'·'));
     return li;
   }));
   const end=step===route.length;
   let text=t('先查 E。有本国住宿和没有本国住宿，会通向两条不同的路。','Start at E. A positive home count and a zero lead to different choices.');
   if(step>0)text=branch==='outer'?t('E 有本国客人。查看 A、B、F、G，检验能否凑成 6、3、2。','E has a home guest. Check A, B, F and G for the allocation 6, 3, 2.'):
     step<3?t('E 为零。现在要知道 C 和 D 加起来是多少。','E is zero. Find the sum of C and D.'):
     branch==='ten'?t('C、D 共 10 夜。查 A、B，看最后一夜是否落在这两个月之外。','C and D hold ten. Check A and B to see whether the last night lies elsewhere.'):
     branch==='nine'?t('C、D 共 9 夜。查 F、G，看余下两夜是否同在一个月。','C and D hold nine. Check F and G to see whether they hold the remaining two nights in one month.'):
     t('C、D 的合计既不是 9 也不是 10，可以收手了。','The sum of C and D is neither nine nor ten. Stop here.');
   if(end)text+=' '+t('问了 '+step+' 次，判定'+dir(result)+'。','After '+step+' questions · '+dir(result)+'.');
   $('#reason').textContent=text;
   $('#next').textContent=end?t('从头问 →','Replay →'):t('问 '+name(route[step])+' 月 →','Ask '+name(route[step])+' →');
   $('#back').disabled=step===0;
   const m=answered.reduce((s,i)=>s|bit(i),0);
   $('#fulltable').replaceChildren(ledger(ledgerX,t('完整账本','Full ledger'),0,m));
 }
 function choose(x){ledgerX=x;step=0;$('#openbook').open=false;showStep()}
 library.onchange=()=>choose(collection[Number(library.value)]);
 $('#random').onclick=()=>{
   const id=Math.floor(Math.random()*g.rows.length);
   if(library.options.length>6)library.remove(6);
   collection[6]=g.rows[id];
   library.add(new Option(t('随机账本 ','Random ledger ')+(id+1),'6'));library.value='6';choose(collection[6]);
 };
 $('#next').onclick=()=>{step=step===g.sequential(ledgerX).route.length?0:step+1;showStep()};
 $('#back').onclick=()=>{if(step>0)step--;showStep()};
 showStep();
 const wall=$('#marks'),sets=g.order.filter(m=>g.size(m)<=6),freq={};
 let selected=-1;
 const tiles=sets.map((m,i)=>{
   const cost=g.plan(m).cost;
   freq[cost]=(freq[cost]||0)+1;
   const tile=add('button');
   tile.dataset.n=cost;tile.tabIndex=-1;
   tile.title=label(m)+' · '+count(cost);tile.setAttribute('aria-label',tile.title);
   tile.onclick=()=>select(i);
   return tile;
 });
 wall.append(...tiles);
 function select(i){
   if(selected>=0){
     tiles[selected].setAttribute('aria-pressed',false);
     tiles[selected].tabIndex=-1;
   }
   selected=i;
   $('#previous-mark').disabled=i===0;
   $('#next-mark').disabled=i===sets.length-1;
   const m=sets[i],p=g.plan(m);
   tiles[i].setAttribute('aria-pressed',true);tiles[i].tabIndex=0;
   $('#serial').textContent='Nº '+String(i+1).padStart(3,'0')+'　/　'+sets.length;
   $('#selection').textContent=label(m);
   $('#cost').textContent=t('先贴 '+g.size(m)+' 枚。最难的回信一来，至少还要 '+g.size(p.second)+' 枚。合计 '+p.cost+' 枚。','Spend '+g.size(m)+' first. The hardest reply requires at least '+g.size(p.second)+' more. Total '+p.cost+'.');
 }
 wall.addEventListener('keydown',e=>{
   const n=getComputedStyle(wall).gridTemplateColumns.split(' ').length;
   const moves={ArrowLeft:-1,ArrowRight:1,ArrowUp:-n,ArrowDown:n,Home:-selected,End:sets.length-1-selected};
   if(!Object.hasOwn(moves,e.key))return;
   e.preventDefault();
   select(Math.min(sets.length-1,Math.max(0,selected+moves[e.key])));
   tiles[selected].focus();
 });
 for(const [cost,n] of Object.entries(freq)){
   const entry=add('span',t(cost+' 枚 · '+n+' 种',cost+' stamps · '+n+' lists'));
   entry.dataset.n=cost;$('#distribution').append(entry);
 }
 $('#previous-mark').onclick=()=>select(selected-1);
 $('#next-mark').onclick=()=>select(selected+1);
 $('#try').onclick=()=>{
   first=sets[selected];second=stage=0;post();
   $('.desk').scrollIntoView({block:'start'});
 };
 select(sets.indexOf(stage?first:16));
})();
