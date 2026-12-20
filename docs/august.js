(() => {
 'use strict';
 const study=ATLAS.places.BE34.nights, model=belgiumTables(study,peakDecision);
 const score=peakDecision(study[2021],study[2022]);
 const months=Array.from({length:12},(_,i)=>t((i+1)+' 月','Jan Feb Mar Apr May Jun Jul Aug Sep Oct Nov Dec'.split(' ')[i]));
 const create=(type,...things)=>{const v=document.createElement(type);v.append(...things);return v};
 const link=(name,url)=>{
   const a=create('a',name);a.target='_blank';a.rel='noopener';a.href=url;return a;
 };
 function ledger(title,table,special){
   const wrap=create('table'),head=wrap.createTHead();
   wrap.createCaption().textContent=title;
   function add(parent,n,values,style){
     const row=parent.insertRow();
     for(const [j,v] of [n,...values].entries()){
       const cell=create(j&&parent!==head?'td':'th',typeof v==='number'?num(v):v);
       if(parent===head)cell.scope='col';
       else if(!j)cell.scope='row';
       row.append(cell);
     }
     if(style)row.className=style;
   }
   add(head,t('月份','Month'),[t('境内','Domestic'),t('境外','Foreign'),t('合计','Total')]);
   const body=wrap.createTBody();
   months.forEach((m,k)=>add(body,m,[table[0][k],table[1][k],model.limit[k]],special(k)));
   const footer=wrap.createTFoot();
   add(footer,t('全年','Year'),[...model.total,model.total[0]+model.total[1]]);
   const peak=table.map(score.peak);
   add(footer,t('最旺两月','Top two'),[...peak,'—'],'peakrow');
   add(footer,t('占比上升','Share rose'),peak.map((v,g)=>v>=model.target[g]?t('是','Yes'):t('否','No')).concat('—'));
   return wrap;
 }
 const slider=$('#allocation');
 const presets={home:model.needHome,abroad:model.lastForeign,half:model.limit[7]/2};
 const pct=x=>100*x/model.limit[7]+'%';
 $('.water').style.setProperty('--start',pct(presets.abroad));
 $('.water').style.setProperty('--stop',pct(presets.home));
 function distribute(){
   const x=+slider.value,y=model.limit[7]-x,split=model.trySplit(x);
   $('#west').textContent=num(x);
   $('#east').textContent=num(y);
   $('#portion').style.width=pct(x);
   slider.setAttribute('aria-valuetext',t('境内 '+num(x)+' 夜，境外 '+num(y)+' 夜',num(x)+' domestic nights and '+num(y)+' foreign nights'));
   $$('#missing span').forEach((n,g)=>{
     const v=split.missing[g];
     n.textContent=v?t('还差 '+num(v)+' 夜',num(v)+' short'):t('已够','Enough');
     n.classList.toggle('met',!v);
   });
   $$('[data-preset]').forEach(b=>b.setAttribute('aria-pressed',presets[b.dataset.preset]===x));
   if($('#split-detail').open)$('#aug-table').replaceChildren(
     ledger(t('假想表 · 只有七月为实测分组','Synthetic table · only July has the observed split'),split.table,j=>j===6?'real':j===7?'move':''));
 }
 slider.oninput=distribute;
 $$('[data-preset]').forEach(b=>b.onclick=()=>{slider.value=presets[b.dataset.preset];distribute()});
 $('#split-detail').ontoggle=distribute;
 distribute();

 let asked=[];
 const buttons=months.map((m,j)=>{
   const b=create('button',create('span',m),create('b','?'));
   b.type='button';b.onclick=()=>{
     if(asked.includes(j)||asked.length>=10)return;
     asked.push(j);paint();
     if(asked.length===10)$('#undo').focus({preventScroll:true});
   };
   $('#months').append(b);
   return b;
 });
 const selection=()=>asked.map(j=>months[j]).join(' → ');
 function paint(){
   const result=model.adversary(asked),full=asked.length===10;
   const left=buttons.map((_,j)=>j).filter(j=>!asked.includes(j));
   $('#tally').textContent=asked.length+' / 10';
   buttons.forEach((b,j)=>{
     const known=asked.includes(j);
     b.classList.toggle('known',known);
     b.classList.toggle('secret',!known&&full);
     b.setAttribute('aria-disabled',known||full);
     b.lastChild.textContent=known?num(result.down[1][j]):'?';
     b.setAttribute('aria-label',known?t(months[j]+'，境外 '+num(result.down[1][j])+' 夜',months[j]+', foreign '+num(result.down[1][j])):
                    t(months[j]+'，尚未问',months[j]+', undisclosed'));
   });
   $('#fill').disabled=full;
   $('#undo').disabled=$('#clear').disabled=!asked.length;
   $('#asked').textContent=asked.length?selection():t('点一个月份，或者让程序补满十问。','Pick a month or let the program choose ten.');
   $('#twins').hidden=!full;
   if(full){
     const a=months[result.donor], b=months[result.receive];
     $('#transfer').textContent=t('还藏着'+a+'和'+b+'。从'+a+'挪一夜境外住宿到'+b+'，境内组反向补回一夜。所有合计不变。境外组最旺两月从 629,303 到 629,304，刚刚越线。',
       'The hidden months are '+a+' and '+b+'. Move one foreign night from '+a+' to '+b+', and one domestic night the other way. Totals hold. The foreign peak goes from 629,303 to 629,304, just enough.');
     const changed=j=>left.includes(j)?'move':'';
     $('#twintables').replaceChildren(
        ledger(t('假想表一 · 没有同时升','Example 1 · Only the domestic share rose'),result.down,changed),
        ledger(t('假想表二 · 两组都升','Example 2 · Both rose'),result.up,changed));
   }else $('#twintables').replaceChildren();
 }
 $('#undo').onclick=()=>{asked.pop();paint()};
 $('#clear').onclick=()=>{asked=[];paint();buttons[0].focus({preventScroll:true})};
 $('#fill').onclick=()=>{
   for(const j of [0,5,3,9,2,10,1,7,11,4,6,8])
     if(!asked.includes(j)&&asked.length<10)asked.push(j);
   paint();$('#undo').focus({preventScroll:true});
 };
 paint();

 const prints=PORTFOLIO.photos,rail=$('#rail');
 function credit(item,full=false){
   return [item.date+'　'+item.author+' · ',link(item.license,item.license_url),' · ',
     link(full?item.title:t('来源','Source'),item.url)];
 }
 $('#kayak').append(...credit(prints[1]));
 for(const pic of prints){
   const image=new Image(pic.width,pic.height);
   image.alt=t(pic.zh,pic.en);image.loading='lazy';image.src='photos/durbuy/'+pic.file;
   const label=create('figcaption',create('p',t(pic.zh,pic.en)),create('p',...credit(pic,true)),create('p',
        t('等比缩小，转为 WebP，未裁切、未加滤镜。',pic.changes),' ',link(t('完整画幅 ↗','Full frame ↗'),image.src)));
   rail.append(create('figure',create('div',image),label));
 }
 const frames=[...rail.children];
 const index=()=>{
   const x=rail.getBoundingClientRect().left;
   const delta=frames.map(f=>Math.abs(f.getBoundingClientRect().left-x));
   return delta.indexOf(Math.min(...delta));
 };
 function move(n){
   const j=Math.min(frames.length-1,Math.max(0,index()+n));
   rail.scrollBy({left:frames[j].getBoundingClientRect().left-rail.getBoundingClientRect().left});
 }
 function current(){
   const i=index();
   $('#frame').textContent='0'+(i+1)+' / 06';
   $('#before').disabled=i===0;$('#after').disabled=i===5;
 }
 $('#before').onclick=()=>move(-1);$('#after').onclick=()=>move(1);
 rail.addEventListener('keydown',event=>{
   if(event.key==='ArrowLeft'||event.key==='ArrowRight'){
     event.preventDefault();move(event.key==='ArrowLeft'?-1:1);
   }
 });
 rail.addEventListener('scroll',current,{passive:true});
 window.addEventListener('resize',current);
 current();
})();
