(() => {
 'use strict';
 const h=window.HOTEL;
 const {current,limits,compare}=hotelBalances(h);
 const root='photos/chicago/';
 const el=(tag,...parts)=>{const x=document.createElement(tag);x.append(...parts);return x};
 const link=(txt,href)=>{const a=el('a',txt);a.href=href;a.target='_blank';a.rel='noopener';return a};
 const source=(p,full=false)=>[p.author,' · ',link(p.license,p.license_url),' · ',
    link(full?p.title:t('来源','Source'),p.url)];
 $('#morning-credit').append(...source(h.photos[1]));

 let guess;
 const news=$('#dispatch'), gate=$('#arrival');
 $$('[data-guess]').forEach(b=>b.onclick=()=>{
   guess=b;
   const messages={
    yes:t('单看这天的阳光和窗户，很容易把外观当成营业的证据。把日期和另一份记录放在一起，答案就变了。','Sunlight on the windows tells us little about the front desk. A dated record changes the picture.'),
    no:t('猜对了。要让别人也能核实这个判断，还得把拍摄日期和另一份记录对上。','Your guess was right. To check it, we need the photograph’s date and a second record.'),
    unsure:t('照片能让我们认出这栋楼。要判断是否营业，还需要另一份有日期的记录。','The building is recognizable. Its operating status needs a second dated record.')
   };
   $('#feedback').textContent=messages[b.dataset.guess];
   $$('.answers [data-guess]').forEach(v=>v.setAttribute('aria-pressed',v===b));
   gate.classList.add('revealed');
   news.hidden=false;
   news.focus({preventScroll:true});
   if(news.getBoundingClientRect().bottom>innerHeight-45)
     news.scrollIntoView({block:'center'});
 });
 $('#again').onclick=()=>{
   gate.classList.remove('revealed');
   news.hidden=true;
   $$('[data-guess]').forEach(v=>v.removeAttribute('aria-pressed'));
   guess.focus({preventScroll:true});
   gate.scrollIntoView();
 };

 const ns='http://www.w3.org/2000/svg';
 function draw(parent,tag,attrs){
   const e=document.createElementNS(ns,tag);
   for(const a in attrs)e.setAttribute(a,attrs[a]);
   parent.append(e);
   return e;
 }
 const svg=draw($('#building'),'svg',{viewBox:'0 0 640 564',preserveAspectRatio:'xMidYMid meet'});
 const layer=draw(svg,'g',{});
 const rect=(x,y,w,h,fill,more={})=>draw(layer,'rect',{x,y,width:w,height:h,fill,...more});
 const path=(d,col='none',fill='none',thick=1,opts={})=>
   draw(layer,'path',{d,stroke:col,fill,'stroke-width':thick,...opts});
 const disc=(x,y,r,fill,opts={})=>draw(layer,'circle',{cx:x,cy:y,r,fill,...opts});
 const defs=draw(svg,'defs',{});
 function grad(id,type,colors,options={}){
   const g=draw(defs,type+'Gradient',{id,...options});
   colors.forEach(([offset,color,a=1])=>draw(g,'stop',{offset,'stop-color':color,'stop-opacity':a}));
   return 'url(#'+id+')';
 }
 const halo=grad('halo','radial',[[0,'#f8c678',.38],[.65,'#e59f6b',.1],[1,'#bc8565',0]]);
 const wall=grad('brick','linear',[[0,'#564044'],[.37,'#382e37'],[1,'#19293a']],{x2:0,y2:1});
 const gold=grad('gilded','linear',[[0,'#bf845f'],[.38,'#efd49d'],[.65,'#b57a52'],[1,'#855441']],{x2:0,y2:1});
 const teal='#446277',bronze='#bd8052',copper='#8f5f4a',night='#102338',dark='#091728';
 const winX=f=>55+18*f+4*Math.floor(f/3)+9*Math.floor(f/9);
 const winY=i=>151+(19-i)*17;
 const centers=[136,319,502];
 // A drawn building with three wings, 27 columns and 20 levels of tellable accounts.
 disc(319,157,289,halo);
 for(let i=0;i<105;i++){
   const x=(i*i*53+130*i+11)%637, y=11+(i*151+i*i*37)%284;
   disc(x,y,.5+((i*11)%6)/9,'#ffefd3',{opacity:.22+(i%6)*.1});
 }
 for(let r of [129,136,197,237,241,287])
   disc(319,288,r,'none',{stroke:'#c59260','stroke-width':r===287?1:.8,opacity:.3});
 for(let i=0;i<27;i++){
   const x=i*25-4, y=234+(i*i*17+133*i+55)%186;
   if(x>44&&x<555)continue;
   rect(x,y,33,545-y,'#14273b');
   rect(x+5,y-11,14,12,'#14273b');
   for(let j=1;j<20&&y+j*13<520;j++)for(let k=0;k<3;k++)
     rect(x+k*9+4,y+j*13,3.5,5,(j+k+i)%4?teal:'#e0a671',{opacity:.48});
 }
 rect(34,146,570,389,night);
 rect(46,143,546,364,wall);
 for(const x of centers){
   const mid=x===319;
   const top=mid?78:104;
   rect(x-89,top,178,67,wall);
   rect(x-86,139,172,357,wall);
   for(let j=-1;j<=1;j++){
     const u=x+58*j;
     rect(u-27,143,54,348,j===0?'#3d3039':'#1a2938',{opacity:.45});
     path('M'+(u-25)+' 146v339h50V146',copper,'none',1.1);
     rect(u-19,top-6,38,6,bronze);
     rect(u-21,top-8,42,2,'#edc493');
     for(let k=-1;k<=1;k++){
       const v=u+k*13;
       rect(v-3,top+5,6,122-top,dark);
       path('M'+(v-4)+' 129V'+(top+4)+'h8V129',copper);
     }
   }
   for(const a of [-88,-30,28,86]){
     rect(x+a-1,137,4,365,night);
     rect(x+a-1,140,1.5,362,bronze);
     rect(x+a-3,137,8,9,gold);
   }
   for(const a of [-77,77]){
     path('M'+(x+a-5)+' '+top+'l5 -23 5 23',copper,night);
     disc(x+a,top-24,1.6,'#fbdb95');
   }
   rect(x-90,top-2,180,3,gold);
   rect(x-91,131,182,6,gold);
   rect(x-91,140,182,2,bronze);
   for(let y of [232,317,402,488]){
     rect(x-85,y,170,2,copper);
     rect(x-85,y+2,170,1,dark);
   }
 }
 for(let x of [227.5,410.5]){
   rect(x-7,146,14,358,'#101f30');rect(x-4,145,8,347,wall);
   path('M'+x+' 140V492',bronze,'none',1,{opacity:.63});
 }
 // A clock above the bookkeeping floor.
 rect(281,62,76,49,wall);
 rect(278,61,82,4,gold);
 rect(286,53,66,8,copper);
 path('M285 53Q319 14 353 53Z',bronze,night,2);
 path('M319 39V13','#deb37d','none',2);
 disc(319,12,3.2,'#ffe3a2');
 rect(300,59,38,49,night);
 disc(319,85,24,'#11253a',{stroke:'#e4a56b','stroke-width':1.7});
 disc(319,85,19,'#ffc97d');
 for(let i=0;i<12;i++){
   const a=Math.PI*i/6;disc(319+16*Math.cos(a),85+16*Math.sin(a),1,night);
 }
 path('M309 79l10 6 4 -11',night,'none',2.2);
 disc(319,85,2,night);
 for(let x of [44,135,226,319,410,501,592]){
   if(x===319)continue;
   path('M'+x+' 112v-20',bronze);
   disc(x,91,2,'#fbd89a');
 }
 rect(37,490,564,45,night);
 for(const x of centers){
   for(let j=-2;j<=2;j++){
     const u=x+33*j;
     path('M'+(u-12)+' 533v-18a12 12 0 0 1 24 0v18',bronze,'#4c3836');
     path('M'+(u-8)+' 533v-18a8 8 0 0 1 16 0v18',copper,dark);
     path('M'+u+' 508v25m-8 -15h16',copper);
   }
   rect(x-90,490,180,4,gold);
   rect(x-90,495,180,2,bronze);
 }
 path('M35 534H603M28 539H610M19 545H619','#8c6953');
 rect(287,496,64,38,'#162636');
 rect(298,504,42,28,bronze);
 rect(301,505,36,27,'#301e25');
 for(let x=303;x<336;x+=9)rect(x,507,6,24,gold);
 path('M281 502l9 -9h58l9 9Z','#e7ba76',night);
 path('M278 504H360','#ffc782','none',3);
 for(let x of [23,98,264,374,540,615]){
   path('M'+x+' 543V505',dark,'none',3);
   disc(x,503,23,halo);disc(x,503,4,'#ffd095');
 }
 const cells=[];
 let level=0, choice, frame=0;
 const f=$('#franchise'), i=$('#incentive');
 const colors=['#ffeeac','#e79a52','#ffd786','#efb766','#f8ca78','#f9dc9a','#ffda86'];
 for(const a of current[0]){
   const [col,,index]=a.elimination;
   const x=winX(col),y=winY(index);
   const g=draw(svg,'g',{class:'pane',transform:'translate('+x+' '+y+')'});
   g.style.setProperty('--tone',colors[(col*17+index*index+col*index*7)%colors.length]);
   g.style.setProperty('--wait',((19-index)*10+col*4)+'ms');
   draw(g,'rect',{class:'light',width:10,height:11,rx:.7});
   draw(g,'path',{d:'M0 4h10M5 4v7M-1 12h12',stroke:'#291e24','stroke-width':.85,opacity:.76});
   draw(g,'rect',{x:-4,y:-3,width:18,height:17,fill:'transparent'});
   g.addEventListener('click',()=>{
     if(g.classList.contains('out'))return;
     f.value=col;i.value=index;
     update();
   });
   cells.push(g);
 }
 const selection=draw(svg,'rect',{class:'pick',width:16,height:16,rx:1});
 const desc=[
   t('抵销总额是 49。只看合计，末行的 19 可以全是摊销，也可以全是抵销。','Eliminations total 49. The last gap of 19 could be all amortization, all eliminations or a mixture.'),
   t('附注 2 和 7 把摊销限定在前两行。末行的 19 只能全部来自抵销。','Notes 2 and 7 assign all amortization to the first two lines. Only eliminations can explain the last 19.'),
   t('再假设两年的特许经营及许可费都没有抵销。基础及其他管理费的抵销额也确定为 30。这条限制由我们添加。','Assume no franchise eliminations in either year. This also fixes base and other management eliminations at 30. We added this restriction.')
 ];
 const keys=[t('特许及许可','Franchise'),t('基础及其他','Base & other'),t('激励管理','Incentive')];
 function tr(parent,title,values,mark=false){
   const head=el('th',title);head.scope='row';
   const row=el('tr',head,...values.map(v=>el('td',v)));
   if(mark)row.className='marked';
   parent.append(row);
 }
 function update(){
   choice=current[level].find(o=>o.elimination[0]===+f.value&&o.elimination[2]===+i.value);
   if(!choice)throw new Error('Excluded allocation');
   const {elimination:e,amortization:a,gaps,index}=choice;
   selection.setAttribute('x',winX(e[0])-3);
   selection.setAttribute('y',winY(e[2])-2.5);
   $('#val-f').value=f.value;$('#val-i').value=i.value;
   const table=$('#deduct tbody');table.replaceChildren();
   keys.forEach((key,j)=>tr(table,key,[a[j],e[j],gaps[j]],j===2));
   $('#number').textContent=t('假想表 ','Table ')+String(index).padStart(3,'0')+' / 540';
 }
 function apply(model) {
   level=model;
   f.disabled=level===2;
   i.disabled=level>0;
   if(i.disabled)i.value=19;
   if(f.disabled)f.value=0;
   $('#locked').textContent=[t('两个滑块都能动。','Both controls are free.'),
    t('附注锁定了第二个滑块。','The notes fix the second control.'),
    t('附注和额外假设锁定了两个滑块。','The notes and the extra assumption fix both controls.')][level];
   $$('[data-model]').forEach(b=>b.setAttribute('aria-pressed',+b.dataset.model===level));
   const allow=new Set(current[level].map(o=>o.index));
   cells.forEach((cell,j)=>cell.classList.toggle('out',!allow.has(j+1)));
   $('#premise').textContent=desc[level];
   $('#possible').textContent=String(allow.size);
   const [low,high]=limits[level][2];
   $('#range').textContent=low===high?String(low):low+' – '+high;
   update();
 }
 $$('[data-model]').forEach(b=>b.onclick=()=>apply(+b.dataset.model));
 f.oninput=i.oninput=update;
 apply(0);
 $('#save-case').onclick=()=>{
   const result={kind:'synthetic 2025 deduction allocation under selected assumptions',
     issuer:h.issuer,unit:h.unit,source:h.filings['2025'].url,
     assumptions:{nonnegative_whole_millions:true,only_two_deductions:true,
       notes_2_and_7:level>0,no_franchise_eliminations_added:level===2},
     fee_order:h.revenue_types_2025.slice(0,3),model_count:current[level].length,
     displayed:choice,all_possible_changes_from_2024_by_row:limits[level],
     interpretation:'Ranges are marginal. Extreme values need not be jointly attainable.'};
   const url=URL.createObjectURL(new Blob([JSON.stringify(result,null,2)+'\n'],{type:'application/json'}));
   const a=el('a');a.href=url;a.download='hilton-synthetic-'+choice.index+'.json';
   document.body.append(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(url),2000);
 };
 function showUS(id){
   const then=compare.reference,now=compare[id];
   $$('[data-us]').forEach(b=>b.setAttribute('aria-pressed',b.dataset.us===id));
   const names=[...keys,t('自有业务','Ownership'),t('其他收入','Other revenue'),t('成本报销','Reimbursements')];
   const table=$('#us-grid tbody'),foot=$('#us-grid tfoot');
   table.replaceChildren();foot.replaceChildren();
   const pair=(a,b)=>a.map((v,j)=>el('span',num(v),el('b',' → '),num(b[j])));
   names.forEach((name,j)=>tr(table,name,pair(then.table[j],now.table[j]),!j));
   tr(foot,t('合计','Total'),pair(then.totals,now.totals));
   const x=now.table[0][0], y=now.table[5][0];
   $('#switch').textContent=t('假想美国特许及许可费 '+num(x)+'，成本报销收入 '+num(y)+'。两项反向变动，合计不变。',
    'Illustrative U.S. fees '+num(x)+', reimbursements '+num(y)+'. They move in opposite directions. Totals hold.');
 }
 $$('[data-us]').forEach(b=>b.onclick=()=>showUS(b.dataset.us));
 showUS('decrease');

 const items=h.photos,full=$('#print-image');
 function choose(n){
   frame=(n+items.length)%items.length;
   const p=items[frame];
   full.src=root+p.file;full.alt=t(p.zh,p.en);
   $('#print-place').textContent=p.place+'　·　'+p.date;
   $('#print-note').textContent=full.alt;
   $('#print-author').replaceChildren(...source(p,true),' · ',link(t('完整画幅 ↗','Full frame ↗'),root+p.file));
   $('#print-changes').textContent=t(frame===0?'从已授权的全景裁片按原比例转为 WebP。沿用作者给出的日期，未取得相机时间。':
     frame===4?'按比例转为 WebP，画幅不变。两处记录的钟点有差异，只采用日期。':'按比例转为 WebP，保留原画幅。',p.changes+(frame===0?' Date from the photographer, no EXIF time available.':frame===4?' Times disagree. We use only the date.':''));
   $('#frame-no').textContent='0'+(frame+1)+' / 0'+items.length;
   $$('#negatives button').forEach((item,j)=>item.setAttribute('aria-pressed',frame===j));
 }
 items.forEach((p,j)=>{
   const img=el('img');img.src=root+p.file;img.alt=t(p.zh,p.en);img.loading='lazy';img.width=p.width;img.height=p.height;
   const b=el('button',img);b.onclick=()=>choose(j);
   $('#negatives').append(b);
 });
 $('#prev-print').onclick=()=>choose(frame-1);
 $('#next-print').onclick=()=>choose(frame+1);
 $('#prints').addEventListener('keydown',evt=>{
   if(!['ArrowLeft','ArrowRight'].includes(evt.key))return;
   evt.preventDefault();choose(frame+(evt.key==='ArrowLeft'?-1:1));
   if(evt.target.closest('#negatives'))$('#negatives').children[frame].focus();
 });
 choose(0);
})();
