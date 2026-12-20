'use strict';
const {places,rules,pairs}=window.ATLAS;
const names=[t('最旺两月','Top two'),t('最旺一月','Top one'),t('最旺三月','Top three'),t('相邻两月','Consecutive'),t('按日均量','Daily means'),t('月度基尼','Gini'),t('月度 HHI','HHI'),t('固定首年权重','Initial mix'),t('固定末年权重','Final mix')];
const descriptions=[
 t('各组、各年分别选住宿夜数最多的两个月，合计除以该组当年总夜数。','Select the two largest months separately for each group and year. Divide their sum by the annual total.'),
 t('仅选住宿夜数最多的一个月，除以该组当年总夜数。','Use only the largest month in each series as a share of the annual total.'),
 t('选住宿夜数最多的三个月，合计除以该组当年总夜数。','Sum the three largest months of each series and divide by its annual total.'),
 t('从 1—2 月到 11—12 月，在同一个自然年内找最旺的相邻两个月。','Use the busiest consecutive pair from January–February through November–December within each year.'),
 t('每月夜数除以当月天数，再算最高的两个日均量占 12 个日均量之和的比例。','Divide each month by its number of days. Divide the top two daily averages by the sum of all twelve averages.'),
 t('计算十二个月之间的基尼系数。分母为全年夜数的 24 倍，分子为所有有序月份对的绝对差之和。','Sum absolute differences over all ordered pairs of months. Divide by 24 times the annual count.'),
 t('把每个月占全年的份额平方后相加。份额越集中，HHI 越高。','Sum the squares of the twelve monthly shares. More concentrated shares give a larger HHI.'),
 t('两年都用首年两组的全年份额重组总体月度分布，再分别取最旺两月。','Weight each group’s monthly share profile by its first-year annual weight in both years. Recompute the two busiest months.'),
 t('两年都用末年两组的全年份额重组总体月度分布，再分别取最旺两月。','Use the final-year mix in both years to combine group profiles. Recompute the two busiest months.')
];
const labels=[t('总体','Total'),t('本国常住','Domestic'),t('境外常住','Foreign')];
const sharp=['top2','adjacent2','top1','top3'];
const shortCode=p=>p[0]+'-'+p[1];
const displayYears=p=>p[1]+'–'+((p[1]+1)%100);
const locationName=p=>places[p[0]].name;
const address=new URL(location.href);
let rule=Math.max(0,rules.indexOf(address.searchParams.get('rule')));
let year=Number(address.searchParams.get('year'));
if(!Number.isInteger(year)||year<2020||year>2024)year=0;
let selected=pairs.find(p=>shortCode(p)===(address.searchParams.get('pair')||'DEC0-2024'));
let filtered=[],stars=[],visible=[],page=1,who=1;
const star=(p,k=rule)=>{const [a,b,c]=p[2][k];return a<0&&b>0&&c>0};
const print=v=>(v>0?'+':v<0?'−':'')+Math.abs(v).toFixed(Math.abs(v)<.001?6:4);
const signed=v=>(v>0?'+':'')+v;
const units=()=>[5,6].includes(rule)?t('指数差 × 100','index change × 100'):t('变化量，百分点','change in percentage points');
function rows(p,y){
  const [d,f]=places[p[0]].nights[y];
  return [d.map((n,i)=>n+f[i]),d,f];
}
function updateLocation(){
  address.searchParams.set('pair',shortCode(selected));
  address.searchParams.set('rule',rules[rule]);
  if(year)address.searchParams.set('year',year);else address.searchParams.delete('year');
  address.hash=location.hash;
  try{history.replaceState(null,'',address.href)}catch{}
}
const extra=$('#extras'),period=$('#period');
extra.add(new Option(t('更多指标','More measures'),''));
for(const r of sharp){
  const b=textNode('button',names[rules.indexOf(r)]);
  b.dataset.rule=r;
  b.onclick=()=>{rule=rules.indexOf(r);refresh(true)};
  $('#measures').append(b);
}
rules.forEach((r,i)=>{if(!sharp.includes(r))extra.add(new Option(names[i],i))});
extra.onchange=()=>{rule=Number(extra.value);refresh(true)};
period.add(new Option(t('全部年份','All years'),'0'));
for(let y=2020;y<2025;y++)period.add(new Option(y+'–'+(y+1),y));
period.value=year;
period.onchange=()=>{year=Number(period.value);refresh(false)};
$('#pin').onclick=()=>{year=2024===year?year:0;period.value=year;selected=pairs.find(p=>shortCode(p)==='DEC0-2024');who=1;refresh(false)};
const canvas=$('#starmap'),ctx=canvas.getContext('2d');
const radius=Math.asinh(50/.05);
const map=v=>Math.asinh(v/.05)/radius;
const still=document.documentElement.classList.contains('still');
let coords=[],anim=0,hovered=null;
const limits=[-20,-2,-.2,0,.2,2,20];
const bound=(v,a,b)=>Math.max(a,Math.min(v,b));
function sizeOfPlot(){
  const {width:w,height:h}=canvas.getBoundingClientRect();
  const z=Math.min(2.5,devicePixelRatio||1);
  canvas.width=Math.round(w*z);canvas.height=Math.round(h*z);ctx.setTransform(z,0,0,z,0,0);
  return {w,h,x:w/2,y:h/2,rx:w/2-18,ry:h/2-25};
}
let bounds;
function position(p,k){
  const [x,b,c]=p[2][k];
  return [bounds.x+map(x)*bounds.rx,bounds.y-map(Math.min(b,c))*bounds.ry];
}
function grid(){
  const {w,h,x,y,rx,ry}=bounds;
  ctx.clearRect(0,0,w,h);
  const sky=ctx.createRadialGradient(x,y,1,x,y,Math.max(x,y)*1.4);
  sky.addColorStop(0,'#14334a');sky.addColorStop(1,'#061425');
  ctx.fillStyle=sky;ctx.fillRect(0,0,w,h);
  const warm=ctx.createRadialGradient(x*.7,y*.825,1,x*.74,y*.78,x);
  warm.addColorStop(0,'#f19b3616');warm.addColorStop(1,'#fbac4b03');
  ctx.fillStyle=warm;ctx.fillRect(0,0,x,y);
  ctx.font='12px system-ui';ctx.textBaseline='middle';
  for(const v of limits){
    const px=x+map(v)*rx,py=y-map(v)*ry;
    ctx.lineWidth=v?.7:1;ctx.strokeStyle=v?'#7dbbc02e':'#96c0cd7c';
    ctx.beginPath();ctx.moveTo(px,23);ctx.lineTo(px,h-22);ctx.moveTo(17,py);ctx.lineTo(w-17,py);ctx.stroke();
    ctx.textAlign='center';ctx.fillStyle='#a6c3d1';
    ctx.fillText(signed(v),px,h-11);
    if(v!==0){ctx.textAlign='left';ctx.fillText(signed(v),5,py-8)}
  }
  ctx.fillStyle='#f6d598';ctx.textAlign='left';
  ctx.fillText(t('两组都升 ↑','Both rise ↑'),w<440?28:38,15);
  ctx.fillStyle='#bfced3';ctx.textAlign='right';
  ctx.fillText(t('总体升 →','Total rises →'),w-16,15);
}
function drawPoint(v){
  const {px:x,py:y,p}=v;
  if(star(p)){
    const size=bounds.w<440?3.6:5.4;
    const glow=ctx.createRadialGradient(x,y,0,x,y,size*3.8);
    glow.addColorStop(0,'#ffdf7d98');glow.addColorStop(1,'#ffd27000');
    ctx.fillStyle=glow;ctx.fillRect(x-size*4,y-size*4,size*8,size*8);
    ctx.fillStyle='#ffdf92';ctx.beginPath();
    ctx.moveTo(x,y-size*1.34);ctx.lineTo(x+size*.35,y-size*.35);ctx.lineTo(x+size,y);
    ctx.lineTo(x+size*.35,y+size*.35);ctx.lineTo(x,y+size*1.34);ctx.lineTo(x-size*.35,y+size*.35);
    ctx.lineTo(x-size,y);ctx.lineTo(x-size*.35,y-size*.35);ctx.closePath();ctx.fill();
  }else{
    ctx.beginPath();
    ctx.fillStyle=year?'#98cbd4b6':'#91c3cf88';
    ctx.arc(x,y,(bounds.w<440?1.2:1.65)*(year?1.33:1),0,2*Math.PI);ctx.fill();
  }
}
function paint(){
  grid();
  for(const c of coords)if(!star(c.p))drawPoint(c);
  for(const c of coords)if(star(c.p))drawPoint(c);
  const mark=coords.find(c=>c.p===selected);
  if(mark){
    ctx.strokeStyle='#fff0c5';ctx.lineWidth=1.1;
    ctx.beginPath();ctx.arc(mark.px,mark.py,bounds.w<440?7:10,0,Math.PI*2);ctx.stroke();
    ctx.fillStyle='#ffefcc';ctx.beginPath();ctx.arc(mark.px,mark.py,2.8,0,Math.PI*2);ctx.fill();
  }
  const h=hovered||mark;
  if(!h)return;
  const label=(bounds.w<440?h.p[0]:locationName(h.p))+' · '+displayYears(h.p);
  ctx.font='13px system-ui';ctx.textAlign='center';ctx.textBaseline='middle';
  const length=Math.min(bounds.w-10,ctx.measureText(label).width+20);
  const candidates=[[-1,-1],[1,-1],[-1,1],[1,1],[0,-1],[0,1]].map(([dx,dy])=>{
    const x=bound(h.px+dx*(length/2+20),length/2+4,bounds.w-length/2-4);
    const y=bound(h.py+dy*29,30,bounds.h-30);
    let overlap=0;
    for(const c of coords){
      if(Math.abs(c.px-x)<length/2+14&&Math.abs(c.py-y)<24)overlap+=star(c.p)||c===mark?80:1;
    }
    return {x,y,overlap};
  });
  const {x,y}=candidates.sort((a,b)=>a.overlap-b.overlap)[0];
  ctx.beginPath();ctx.strokeStyle='#fbdfad77';ctx.lineWidth=.8;
  ctx.moveTo(h.px,h.py);ctx.lineTo(x,y);ctx.stroke();
  ctx.fillStyle='#08152aeb';ctx.fillRect(x-length/2,y-13,length,26);
  ctx.fillStyle='#fff2d3';ctx.fillText(label,x,y,length-12);
}
function layout(animate=false){
  cancelAnimationFrame(anim);anim=0;hovered=null;
  bounds=sizeOfPlot();
  const previous=new Map(coords.map(c=>[c.p,[c.px,c.py]]));
  coords=filtered.map(p=>{
    const [px,py]=position(p,rule);
    const [a,b]=previous.get(p)||[px,py];
    return {p,px,py,a,b,x:px,y:py};
  });
  if(!animate||still||!previous.size){paint();return}
  const start=performance.now();
  function move(ts){
    const v=bound((ts-start)/670,0,1),u=v*v*(3-2*v);
    for(const c of coords){c.px=c.a+(c.x-c.a)*u;c.py=c.b+(c.y-c.b)*u}
    paint();
    anim=v<1?requestAnimationFrame(move):0;
  }
  anim=requestAnimationFrame(move);
}
function hit(e){
  const rect=canvas.getBoundingClientRect(),x=e.clientX-rect.left,y=e.clientY-rect.top;
  let best=null,distance=16;
  for(const c of coords){
    const d=Math.hypot(c.px-x,c.py-y)/(star(c.p)?1.42:1);
    if(d<distance){best=c;distance=d}
  }
  return best;
}
canvas.onpointermove=e=>{if(anim||e.pointerType==='touch')return;const h=hit(e);if(h!==hovered){hovered=h;paint();canvas.style.cursor=h?'pointer':'default'}};
canvas.onpointerleave=()=>{hovered=null;if(!anim)paint()};
canvas.onclick=e=>{const h=hit(e);if(h){hovered=null;choose(h.p)}};
new ResizeObserver(()=>layout()).observe(canvas);
function tableRow(tbl,data,header=false){
  const tr=document.createElement('tr');
  data.forEach((str,i)=>{const c=textNode(header||!i?'th':'td',str);if(header||!i)c.scope=header?'col':'row';tr.append(c)});
  tbl.append(tr);return tr;
}
function mini(){
  const row=rows(selected,selected[1]+1)[who];
  const el=$('#mini');el.replaceChildren();
  const highest=Math.max(...row);
  const show=i=>{$('#hoverread').textContent=labels[who]+' · '+(selected[1]+1)+' / '+(i+1)+' · '+num(row[i])+t(' 夜',' nights')};
  row.forEach((v,i)=>{
    const b=document.createElement('button');
    const bar=document.createElement('i');bar.style.height=(v*100/highest)+'%';
    b.append(bar,textNode('span',i+1));
    b.onfocus=b.onmouseenter=b.onclick=()=>show(i);
    b.setAttribute('aria-label',labels[who]+' · '+(selected[1]+1)+' / '+(i+1)+' · '+num(v)+t(' 夜',' nights'));
    el.append(b);
  });
  show(row.indexOf(highest));
  $$('#delta button').forEach((b,i)=>b.setAttribute('aria-pressed',i===who));
}
function showDetails(){
  const p=selected;
  const length=rule===1?1:rule===2?3:2;
  $('#registry').href='records.html?pair='+shortCode(p)+(en?'&lang=en':'')+'#reader';
  $('#certify').href='windows.html?pair='+shortCode(p)+'&h='+length+(en?'&lang=en':'')+'#desk';
  $('#certify').textContent=t('核验最旺'+['','一','两','三'][length]+'月需要哪些明细 →','Test the evidence for the top '+length+(length===1?' month →':' months →'));
  const [a,b,c]=p[2][rule];
  $('#geo').textContent=p[0]+' · '+displayYears(p);$('#place').textContent=locationName(p);
  $('#caption').textContent=star(p)?t('总体下降，两组都上升。','Total fell, both groups rose.'):
     (a<0?Math.max(b,c)>0?t('总体下降，只有一组上升。','Total fell, one group rose.'):t('总体下降，两组均未上升。','Total fell, neither group rose.'):t('总体没有下降。','The total did not fall.'));
  $('#caption').classList.toggle('gold',star(p));
  $('#delta').replaceChildren(...p[2][rule].map((v,i)=>{
    const btn=textNode('button','');btn.append(textNode('span',labels[i]),textNode('strong',print(v)));
    btn.onclick=()=>{who=i;mini()};return btn;
  }));
  $('#unit').textContent=names[rule]+' · '+units();
  $('#datatitle').textContent=locationName(p)+'　'+displayYears(p)+t(' 逐月明细',' · Monthly counts');
  mini();
  const previous=rows(p,p[1]),later=rows(p,p[1]+1);
  const tab=$('#values');tab.replaceChildren();
  tableRow(tab,[t('月份','Month'),...[0,1].flatMap(n=>labels.map(l=>(p[1]+n)+' '+l))],true);
  for(let m=0;m<13;m++)tableRow(tab,[m===12?t('全年','Year'):String(m+1),...[...previous,...later].map(r=>num(m===12?r.reduce((x,y)=>x+y,0):r[m]))]);
  $$('[data-pair]').forEach(btn=>btn.setAttribute('aria-pressed',btn.dataset.pair===shortCode(p)));
  for(const b of $$('.goldnav button'))b.disabled=!stars.length;
  updateLocation();
}
function choose(p,fromList=false){
  selected=p;showDetails();paint();
  if(fromList)$('#explore').scrollIntoView();
}
function step(k){
  if(!stars.length)return;
  const idx=stars.indexOf(selected);
  choose(stars[idx<0?(k>0?0:stars.length-1):(idx+k+stars.length)%stars.length]);
}
$('#backstar').onclick=()=>step(-1);$('#forwardstar').onclick=()=>step(1);
$('#download').onclick=()=>{
  const [g,y,d]=selected;
  const content={source:'Eurostat TOUR_OCC_NIN2M',url:'https://doi.org/10.2908/TOUR_OCC_NIN2M',accessed:'2026-12-20',
    note:'EU27 selection, filtered and recalculated by What Follows? Eurostat is not responsible for this adaptation.',
    documentation:GH+'/tree/main/tourism/sensitivity',geo:g,name:locationName(selected),order:['TOTAL','DOM','FOR'],
    monthly_guest_nights:{[y]:rows(selected,y),[y+1]:rows(selected,y+1)},
    change_x100:Object.fromEntries(rules.map((k,i)=>[k,d[i]]))};
  const link=document.createElement('a');
  link.href=URL.createObjectURL(new Blob([JSON.stringify(content,null,2)],{type:'application/json'}));link.download=g+'-'+y+'-'+(y+1)+'.json';
  document.body.append(link);link.click();link.remove();setTimeout(()=>URL.revokeObjectURL(link.href),5000);
};
const per=12;
function filterList(){
  const norm=s=>s.normalize('NFD').replace(/[\u0300-\u036f]/g,'').toLowerCase();
  const q=norm($('#searchplace').value.trim());
  visible=filtered.filter(p=>(!$('#goldonly').checked||star(p))&&norm(p[0]+' '+locationName(p)+(p[0]==='DEC0'?' 萨尔州':'')).includes(q));
  page=1;list();
}
function list(){
  const n=Math.max(1,Math.ceil(visible.length/per));
  $('#pagenum').textContent=page+' / '+n;$('#prev').disabled=page===1;$('#next').disabled=page>=n;
  $('.paginator').hidden=n<2;
  $('#paircount').textContent=names[rule]+' · '+units()+' · '+num(visible.length)+t(' 组',' pairs');
  const table=$('#list');table.replaceChildren();
  tableRow(table,[t('地区','Region'),t('年份','Years'),...labels],true);
  for(const p of visible.slice((page-1)*per,page*per)){
    const tr=tableRow(table,['',displayYears(p),...p[2][rule].map(print)]);
    const btn=textNode('button',locationName(p)+'  ·  '+p[0]);btn.dataset.pair=shortCode(p);
    btn.setAttribute('aria-pressed',p===selected);
    btn.onclick=()=>choose(p,true);tr.firstChild.append(btn);
    if(star(p)){tr.className='gold';btn.prepend('✦ ')}
  }
}
$('#prev').onclick=()=>{page--;list();$('#records').scrollIntoView()};
$('#next').onclick=()=>{page++;list();$('#records').scrollIntoView()};
$('#goldonly').onchange=$('#searchplace').oninput=filterList;
function refresh(animate){
  filtered=pairs.filter(p=>!year||p[1]===year);
  stars=filtered.filter(p=>star(p));
  if(!filtered.includes(selected))selected=filtered.find(p=>p[0]===selected?.[0])||stars[0]||filtered[0];
  const falls=filtered.filter(p=>p[2][rule][0]<0).length;
  const overlap=stars.filter(p=>star(p,0)).length;
  $('#total-stars').textContent='✦ '+stars.length+' / '+num(filtered.length)+t(' 组反转',' reversals');
  $('#other-stars').textContent=rule?t('与最旺两月重合 '+overlap+' 组',overlap+' shared with the top two'):t('其中总体下降 '+num(falls)+' 组',num(falls)+' total declines');
  $('#definition').textContent=descriptions[rule];
  $$('[data-rule]').forEach(b=>b.setAttribute('aria-pressed',b.dataset.rule===rules[rule]));
  extra.value=sharp.includes(rules[rule])?'':rule;extra.classList.toggle('active',!!extra.value);
  const anchor=$('#special');anchor.replaceChildren();
  const text=stars.length?t('金色点','Gold points'):t('这一年段和指标下没有反转。','No reversals under these settings.');
  anchor.append(textNode('span',text));
  stars.forEach(p=>{
    const b=textNode('button',locationName(p)+' · '+displayYears(p));b.dataset.pair=shortCode(p);
    b.onclick=()=>choose(p);anchor.append(b);
  });
  filterList();showDetails();layout(animate);
}
refresh(false);
