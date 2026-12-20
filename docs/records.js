'use strict';
(()=>{
 const {records}=PORTFOLIO,{places}=ATLAS;
 const keys=Object.keys(records);
 const yes=r=>r.dom_up&&r.for_up;
 const depends=r=>r.single!==null&&r.single>r.C;
 const kind=r=>depends(r)?'joint':yes(r)?'yes':'no';
 const colour={joint:'#ff9e7b',yes:'#ffd38b',no:'#88cbd2'};
 const priority={no:0,yes:1,joint:2};
 const district=k=>places[k.split('-')[0]];
 const year=k=>Number(k.split('-')[1]);
 const years=k=>year(k)+' – '+(year(k)+1);
 const normal=v=>v.toLowerCase().normalize('NFD').replace(/[\u0300-\u036f]/g,'').trim();
 const address=new URL(location.href);
 const input=address.searchParams.get('pair');
 let key=Object.hasOwn(records,input)?input:'BE34-2021',record=records[key];
 const maskArg=address.searchParams.get('mask');
 let mask=/^\d{1,4}$/.test(maskArg)&&Number(maskArg)<4096?Number(maskArg):record.example;
 let logic,base,row,view,visible=keys,mode='C';
 const buttons=$('#streets'),cost=$('#cost'),cat=$('#category'),place=$('#place'),pair=$('#pair');
 const countBits=n=>n.toString(2).replaceAll('0','').length;
 const form=(n,z,e)=>t(num(n)+z,num(n)+' '+e+(n===1?'':'s'));
 const months=n=>form(n,' 个月','month');
 const group=[t('境内','Domestic'),t('境外','Foreign')];
 const mon=Array.from({length:12},(_,i)=>t(i+1+' 月','Jan Feb Mar Apr May Jun Jul Aug Sep Oct Nov Dec'.split(' ')[i]));
 const disclosed=j=>!!(mask&(1<<j));
 const positive=[t('没升','Did not rise'),t('上升','Rose')];
 const buckets={};
 const canvas=$('#lamps'),ctx=canvas.getContext('2d'),still=document.documentElement.classList.contains('still');
 const rank=k=>priority[kind(records[k])];
 for(const name of ['C','F']){
   const order=keys.slice().sort((a,b)=>rank(a)-rank(b)||records[a][name==='C'?'F':'C']-records[b][name==='C'?'F':'C']);
   const arr=Array.from({length:12},()=>[]);
   for(const k of order)arr[records[k][name]].push(k);
   buckets[name]=arr;
 }
 const hue=Object.fromEntries(keys.map(k=>[k,colour[kind(records[k])]]));
 let positions={},frame=0;
 function draw(moving=false){
   cancelAnimationFrame(frame);
   const {width:w,height:h}=canvas.getBoundingClientRect(),scale=Math.min(devicePixelRatio||1,3);
   if(!w||!h)return;
   canvas.width=Math.round(w*scale);canvas.height=Math.round(h*scale);ctx.setTransform(scale,0,0,scale,0,0);
   const col=w/12,n=Math.max(8,Math.min(20,Math.floor(col/3.65)));
   const dx=.82*col/n,dy=(h-44)/Math.ceil(811/n),bw=Math.max(1,dx*.62),bh=Math.max(1.4,dy*.66);
   const dest={};
   buckets[mode].forEach((bin,i)=>{
     const el=buttons.children[i];
     el.style.setProperty('--level',(Math.ceil(bin.length/n)*dy+8)+'px');
     bin.forEach((k,j)=>dest[k]=[col*(i+.09)+(j%n)*dx+(dx-bw)/2,h-(Math.floor(j/n)+1)*dy]);
   });
   const origin=positions,start=performance.now();
   const animate=moving&&!still&&!!origin[keys[0]];
   function render(now){
     const t=animate?Math.min(1,(now-start)/1150):1;
     const next={};
     ctx.clearRect(0,0,w,h);
     for(let i=0;i<keys.length;i++){
       const k=keys[i],end=dest[k],first=origin[k]||end;
       const u=t===1?1:Math.max(0,Math.min(1,(t-(i%19)*.009)*1.23));
       const v=u*u*(3-2*u),x=first[0]+(end[0]-first[0])*v;
       const y=first[1]+(end[1]-first[1])*v-Math.min(h*.22,Math.abs(end[0]-first[0])*.23)*4*v*(1-v);
       next[k]=[x,y];
       ctx.fillStyle=hue[k];
       ctx.globalAlpha=i%7===0?.69:(i%5===0?.84:1);
       ctx.fillRect(x,y,bw,bh);
     }
     positions=next;ctx.globalAlpha=1;
     if(t<1)frame=requestAnimationFrame(render);
   }
   render(start);
 }
 cost.add(new Option(t('全部月数','Any length'),''));
 for(let i=0;i<12;i++){
   cost.add(new Option(months(i),String(i)));
   const b=textNode('button','');
   b.append(textNode('span',''),textNode('b',String(i)));
   b.onclick=()=>{
     place.value='';cat.value='all';
     cost.value=cost.value===String(i)?'':String(i);
     refresh();
     $('#reader').scrollIntoView({block:'start'});
     pair.focus({preventScroll:true});
   };
   buttons.append(b);
 }
 function repaint(){
   $$('#streets button').forEach((b,i)=>b.setAttribute('aria-pressed',cost.value===String(i)));
   $$('[data-case]').forEach(b=>b.setAttribute('aria-pressed',b.dataset.case===key&&!!visible.length));
 }
 function sort(moving){
   const c=mode==='C';
   $('#question').textContent=c?t('知道了答案，最短能写多短？','How short a proof can you show?'):t('不知道答案，最少要问几个月？','How long a list guarantees a decision?');
   $('#remark').textContent=c?t('看过整张表，360 次比较只需出示两个月。另有 167 次，光看合计就知道两组不可能都升。','With hindsight, two months suffice and are necessary in 360 comparisons. In another 167 the totals alone rule out two increases.'):t('事先写好清单，811 次比较需要列满十一个月。最后一个月可以从全年总量中扣出来。','For a fixed list, 811 comparisons require eleven months. Subtraction from the annual totals gives the last month.');
   $('#filtertitle').textContent=t('所需月数','Months required')+' · '+mode;
   $$('[data-mode]').forEach(b=>b.setAttribute('aria-pressed',b.dataset.mode===mode));
   buckets[mode].forEach((bin,i)=>{
     const b=buttons.children[i];
     b.firstChild.textContent=bin.length;
     b.disabled=!bin.length;cost.options[i+1].disabled=!bin.length;
     b.setAttribute('aria-label',months(i)+', '+form(bin.length,' 项比较','comparison'));
   });
   draw(moving);
 }
 $$('[data-mode]').forEach(b=>b.onclick=()=>{
   if(mode===b.dataset.mode)return;
   mode=b.dataset.mode;cost.value='';sort(true);refresh();
 });
 new ResizeObserver(()=>draw()).observe(canvas);
 window.addEventListener('resize',()=>draw());
 function refresh(force=false){
   const query=normal(place.value);
   visible=keys.filter(k=>{
     const r=records[k];
     if(cost.value!==''&&r[mode]!==Number(cost.value))return false;
     if(cat.value==='yes'&&!yes(r)||cat.value==='no'&&yes(r)||cat.value==='joint'&&!depends(r))return false;
     return !query||normal(k+' '+district(k).name+' '+years(k)).includes(query);
   });
   pair.replaceChildren();
   const opts=document.createDocumentFragment();
   for(const k of visible)opts.append(new Option(k.split('-')[0]+'　'+district(k).name+'　'+years(k),k));
   pair.append(opts);
   $('#empty').hidden=!!visible.length;
   $('#sheet').hidden=pair.disabled=!visible.length;
   if(!visible.length){
     $('#prev').disabled=$('#next').disabled=true;
     $('#matches').textContent=t('没有结果','No matches');
     repaint();return;
   }
   const next=visible.includes(key)?key:visible[0];
   choose(next,force||next!==key);
 }
 function resetFilters(){
   place.value=cost.value='';cat.value='all';
 }
 function choose(k,reset=true){
   key=pair.value=k;record=records[key];
   if(reset)mask=record.example;
   const i=visible.indexOf(k),geo=k.split('-')[0];
   $('#prev').disabled=i<=0;$('#next').disabled=i>=visible.length-1;
   $('#matches').textContent=num(i+1)+' / '+num(visible.length);
   const data=district(k);
   base=data.nights[year(k)];row=data.nights[year(k)+1];logic=peakDecision(base,row);
   $('#code').textContent=geo+'　　 '+years(k);
   $('#title').textContent=data.name;
   $('#actual').href='atlas.html?pair='+key+(en?'&lang=en':'')+'#explore';
   const lines=[['',...group],[t('全年夜数','Annual total'),...logic.total.map(num)],[t('最旺两月上升门槛','Peak needed'),...logic.target.map(num)]];
   $('#measures').replaceChildren(...lines.flatMap((r,i)=>r.map((txt,j)=>textNode(i&&j?'strong':'span',txt))));
   $('#short').textContent=t('一份最短证据','One shortest proof')+' · '+record.C;
   $('#fixed').textContent=t('事先清单','Fixed list')+' · '+record.F;
   repaint();update();
 }
 pair.onchange=()=>choose(pair.value);
 for(const filter of [cost,cat])filter.onchange=()=>refresh();
 place.oninput=()=>refresh();
 $('#restore').onclick=()=>{resetFilters();refresh()};
 $$('[data-case]').forEach(b=>b.onclick=()=>{resetFilters();key=b.dataset.case;refresh(true)});
 for(const [id,step] of [['#prev',-1],['#next',1]])$(id).onclick=()=>choose(visible[visible.indexOf(key)+step]);
 const fields=mon.map((m,j)=>{
   const b=textNode('button','');
   b.append(textNode('span',m),textNode('strong',''),textNode('span','','dom'),textNode('span','','for'));
   $('#months').append(b);
   b.onclick=()=>{mask^=1<<j;update()};
   return b;
 });
 for(const [id,get] of [['#none',()=>0],['#every',()=>4095],['#short',()=>record.example],['#fixed',()=>4095^record.omit]])
   $(id).onclick=()=>{mask=get();update()};
 const shortest=new Map();
 function find(){
   if(!shortest.has(key)){
     const current=[record.example];
     if(record.shortest>1){
       for(let m=0;m<4096;m++){
         if(m===record.example||countBits(m)!==record.C)continue;
         if(logic.evaluate(m,false).verdict!=='open')current.push(m);
       }
     }
     if(current.length!==record.shortest)throw Error('Unexpected certificate count');
     shortest.set(key,current);
   }
   return shortest.get(key);
 }
 $('#another').onclick=()=>{
   const alternatives=find();
   mask=alternatives[(alternatives.indexOf(mask)+1)%alternatives.length];update();
 };
 function explain(){
   const {verdict,kind,can,min}=view;
   if(verdict==='yes')return t('无论余下各月怎样分，境内组最旺两月合计至少 '+num(min[0])+' 夜，境外组至少 '+num(min[1])+' 夜。两边都达到门槛。',
      'Even at their separate minima the busiest pairs reach '+num(min[0])+' domestic nights and '+num(min[1])+' foreign nights. Both meet the thresholds.');
   if(verdict==='open')return t('两组都升和没有同时升，都能与眼前的数字相符。展开下面的表格，看看两种分配。','The disclosed counts allow two increases. They also allow at least one group to miss its target. The tables below show how.');
   if(kind==='joint')return t('境内组单独有机会，境外组单独也有机会。可是两边需要用到的月份，加起来装不下各自的最低需求。','Each group could still rise in a different table. No choice of peak months has room for both requirements together.');
   if(!can[0]&&!can[1])return t('哪怕分开看，两组都已不可能达到门槛。','Even taken separately, neither group can reach its threshold.');
   const g=can[0]?1:0;
   return t(group[g]+'组在任何可行的分配中都达不到门槛。这一组就足以否定两组都升。','The '+group[g].toLowerCase()+' group cannot meet its threshold in any compatible table. That alone rules out two increases.');
 }
 function depth(){
   let s=t('对这张真实账本，最少要看 '+record.C+' 个月。有 '+num(record.shortest)+' 种同样短的选法。',
     'For the published table the minimum is '+months(record.C)+'. '+(record.shortest===1?'Only one set works at this length.':num(record.shortest)+' sets work at this length.'));
   if(record.single!==null)s+=t(' 要指出至少一个确定没升的组，最少要看 '+record.single+' 个月。',' Naming a particular group that could not have risen takes at least '+months(record.single)+'.');
   if(record.joint>0)s+=t(' 其中 '+num(record.joint)+' 种最短选法只排除了两组同时升。',' Of the shortest sets, '+num(record.joint)+' rule'+(record.joint===1?'s':'')+' out the joint increase while leaving each increase possible.');
   return s;
 }
 function update(){
   view=logic.evaluate(mask);
   const n=countBits(mask);
   fields.forEach((b,j)=>{
     const seen=disclosed(j),dom=seen?num(row[0][j]):'?',other=seen?num(row[1][j]):'?';
     b.setAttribute('aria-pressed',seen);
     b.children[1].textContent=num(logic.limit[j]);
     b.children[2].textContent=dom;b.children[3].textContent=other;
     b.setAttribute('aria-label',[mon[j],t('合计 ','Total ')+num(logic.limit[j]),group[0]+' '+dom,group[1]+' '+other].join(', '));
   });
   $('#sheet').dataset.decision=view.kind;
   $('#count').textContent=t('已知分组','Disclosed splits')+'　'+n+' / 12';
   $('#verdict').textContent=({open:t('仍说不准。','Still open.'),yes:t('两组都升。','Both rose.'),no:t('没有同时升。','Not both.')})[view.verdict];
   $('#reason').textContent=explain();
   $('#depth').textContent=depth();
   $('#another').hidden=record.shortest<=1;
   const choices=find(),i=choices.indexOf(mask);
   $('#another').textContent=t('换一份最短证据','Try another shortest set')+(i>=0?' · '+(i+1)+' / '+num(choices.length):'')+' →';
   const page=new URL(location.href);
   page.searchParams.set('pair',key);page.searchParams.set('mask',mask);
   try{history.replaceState(null,'',page.href)}catch{}
   page.hash='reader';$('#permalink').href=page.href;
   examples();
 }
 function examples(){
   let cases=[];
   if(view.verdict==='open')cases=[
     ['both',t('构造 · 都升','Example · both rose'),view.both],
     ['fail',t('构造 · 未同时升','Example · not both'),view.fail]];
   else if(view.kind==='joint')cases=[
     ['dom',t('构造 · 境内升','Example · domestic rose'),view.solo[0]],
     ['for',t('构造 · 境外升','Example · foreign rose'),view.solo[1]]];
   else if(mask!==4095&&countBits(mask)<11){
     if(view.both)cases.push(['both',t('构造 · 都升','Example · both rose'),view.both]);
     if(view.fail)cases.push(['fail',t('构造 · 未同时升','Example · not both'),view.fail]);
     if(view.can[0]!==view.can[1]){
       const g=view.can[0]?0:1;
       cases.push(['solo',t('构造 · '+group[g]+'升','Example · '+group[g].toLowerCase()+' rose'),view.solo[g]]);
     }
   }
   cases.push(['published',t('真实账本','Published table'),row]);
   const box=$('#variants');box.replaceChildren();
   for(const [name,label,table] of cases){
     const b=textNode('button',label);b.dataset.view=name;
     b.onclick=()=>{
       for(const btn of box.children)btn.setAttribute('aria-pressed',btn===b);
       show(table,label);
     };
     box.append(b);
   }
   box.firstChild.click();
 }
 function show(table,label){
   const tableEl=document.createElement('table');
   const caption=textNode('caption',label+'　·　'+(year(key)+1));
   tableEl.append(caption);
   const add=(head,values,cls='',header=false)=>{
     const tr=textNode('tr','',cls);
     const th=textNode('th',head);th.scope=header?'col':'row';tr.append(th);
     for(const v of values){
       const td=textNode(header?'th':'td',v);if(header)td.scope='col';tr.append(td);
     }
     return tr;
   };
   tableEl.createTHead().append(add(t('月份','Month'),[...group,t('合计','Total')],'',true));
   const body=tableEl.createTBody();
   for(let j=0;j<12;j++)body.append(add(mon[j],[...table.map(r=>num(r[j])),num(logic.limit[j])],disclosed(j)?'real':''));
   const peaks=table.map(logic.peak);
   const foot=tableEl.createTFoot();
   foot.append(add(t('两月','Peak'),[...peaks.map(num),'—']),
        add(t('门槛','Target'),[...logic.target.map(num),'—']),
        add(t('占比','Share'),[...peaks.map((v,g)=>positive[Number(v>=logic.target[g])]),'—']));
   $('#example').replaceChildren(tableEl);
 }
 $('#download').onclick=()=>{
   const packet={
     source:'https://doi.org/10.2908/TOUR_OCC_NIN2M',snapshot:'2026-12-20',key,region:district(key).name,
     rule:'Each residence group has a strictly larger share of guest-nights in its own two busiest months than one year earlier.',
     units:'guest-nights',row_order:['domestic','foreign'],columns:'January to December',first_year:year(key),
     baseline:base,current_annual_totals:logic.total,current_monthly_totals:logic.limit,
     mask,mask_convention:'January is the least significant bit. One means disclosed.',
     answers:row.map(r=>r.map((v,j)=>disclosed(j)?v:null)),required_peaks:logic.target,
     verdict:view.verdict,requires_joint_exclusion:view.kind==='joint',possible_separately:view.can,
     separate_minimum_peaks:view.min,
     hypothetical_examples:{both:view.both,not_both:view.fail,domestic_passes:view.solo[0],foreign_passes:view.solo[1]},
     published_table_summary:{minimum_evidence_length:record.C,number_of_shortest_sets:record.shortest,
       shortest_sets_requiring_joint_exclusion:record.joint,minimum_length_naming_a_failure:record.single},
     minimum_fixed_list_length:record.F,link:$('#permalink').href.startsWith('https:')?$('#permalink').href:null,
     methods:GH+'/tree/main/tourism/portfolio'
   };
   const url=URL.createObjectURL(new Blob([JSON.stringify(packet,null,2)+'\n'],{type:'application/json'}));
   const a=document.createElement('a');a.download='evidence-'+key+'-'+mask+'.json';a.href=url;
   document.body.append(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(url),30000);
 };
 sort(false);refresh();
})();
