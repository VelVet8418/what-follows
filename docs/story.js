'use strict';
const [saar,screen] = window.REPORT;
const base = saar.published_2024;
const now = saar.published_2025;
const months = en ? 'Jan Feb Mar Apr May Jun Jul Aug Sep Oct Nov Dec'.split(' ') : Array.from({length:12},(_,i)=>i+1+'月');
const groups = [t('全州','All guests'),t('境内常住','Domestic'),t('境外常住','Foreign')];
const intro = $('#opening'), legend = $('#legend'), ride = $('#ride'), car = $('#car'), cabin = $('#inside'), train = $('#express');
const windowView = $('#beyond');
const up=$('.upstream');
const showUp=()=>{up.hidden=scrollY<ride.offsetHeight-10};
showUp();addEventListener('scroll',showUp,{passive:true});
const still = document.documentElement.classList.contains('still');
const clamp = x => Math.max(0,Math.min(1,x));
const ease = x => clamp(x)**2*(3-2*clamp(x));
function renderRide() {
  if (still) return;
  const p = clamp(scrollY / Math.max(ride.offsetHeight-$('#cinema').offsetHeight,1));
  const fading = ease((p-.01)/.24);
  const enter = ease((p-.17)/.6);
  const seated = ease((p-.68)/.18);
  intro.style.opacity = legend.style.opacity = 1-fading;
  intro.style.translate = '0 '+(-45*fading)+'px';
  intro.inert = legend.inert = p>.2;
  train.style.transform = 'translate('+(-6+35*p)+'%,'+(.945-5.507*p)+'%)';
  car.style.opacity = ease((p-.22)/.2);
  car.style.scale = (1+1.45*(1-enter)).toFixed(4);
  windowView.style.transform = 'translateX('+(-4+4*enter)+'%) scale('+(1.09-.09*enter)+')';
  cabin.style.opacity = seated;
  cabin.classList.toggle('active',p>.74);
  cabin.inert = p<=.74;
}
let frameId;
const requestPaint = () => {
  if(frameId) return;
  frameId = requestAnimationFrame(()=>{renderRide();frameId=null});
};
addEventListener('scroll',requestPaint,{passive:true});
addEventListener('resize',requestPaint);
addEventListener('pageshow',requestPaint);
renderRide();
if(still) $('#board span').textContent = t('翻开账本','Open the ledger');
$('#board').addEventListener('click',()=>{
  if(still) {$('#book').scrollIntoView(); return}
  const end = ride.offsetHeight-$('#cinema').offsetHeight;
  const start = scrollY;
  const when=performance.now();
  let cancelled=false;
  const abort=()=>{cancelled=true};
  const events=['wheel','touchstart','keydown','pointerdown'];
  const opts={once:true,passive:true};
  events.forEach(e=>addEventListener(e,abort,opts));
  function next(time){
    const fraction=clamp((time-when)/2200);
    if(!cancelled) scrollTo({top:start+(end-start)*ease(fraction),behavior:'instant'});
    if(!cancelled && fraction<1) requestAnimationFrame(next);
    else{
      events.forEach(e=>removeEventListener(e,abort));
      if(!cancelled){renderRide();$('#inside a').focus({preventScroll:true})}
    }
  }
  requestAnimationFrame(next);
});
// User-initiated sound. A filtered wind bed, paired rail joints and sparse harmonics.
let audio;
function createAmbience(){
  const ctx=new (window.AudioContext||window.webkitAudioContext)();
  const master=ctx.createGain();master.gain.value=.0001;master.connect(ctx.destination);
  const length=ctx.sampleRate*8, buf=ctx.createBuffer(1,length,ctx.sampleRate);
  const arr=buf.getChannelData(0);
  for(let i=0;i<length;i++) {
    const beat=(i/ctx.sampleRate)%.8;
    const rail=Math.exp(-beat*37)+(beat>.16?.82*Math.exp(-(beat-.16)*37):0);
    arr[i]=(Math.random()*2-1)*(.47+rail*1.25+.05*Math.sin(i/ctx.sampleRate*Math.PI));
  }
  const src=ctx.createBufferSource();src.buffer=buf;src.loop=true;
  const filter=ctx.createBiquadFilter();filter.type='lowpass';filter.frequency.value=570;filter.Q.value=.32;
  src.connect(filter);filter.connect(master);src.start();
  [65.41,98,130.81,196,293.66,392].forEach((v,i)=>{
    const osc=ctx.createOscillator(),gain=ctx.createGain(),lfo=ctx.createOscillator(),shape=ctx.createGain();
    osc.frequency.value=v;lfo.frequency.value=.028+.013*i;shape.gain.value=.048/(i+1);
    gain.gain.value=.05/(1+i);
    lfo.connect(shape);shape.connect(gain.gain);osc.connect(gain);gain.connect(master);
    osc.start();lfo.start();
  });
  return {ctx,master};
}
const sound=$('#sound');
if(!window.AudioContext&&!window.webkitAudioContext)sound.hidden=true;
let pauseAudio;
sound.addEventListener('click',async()=>{
  const enable=sound.getAttribute('aria-pressed')!=='true';
  if(!audio) audio=createAmbience();
  clearTimeout(pauseAudio);
  if(enable) await audio.ctx.resume();
  audio.master.gain.setTargetAtTime(enable?.28:.00001,audio.ctx.currentTime,.08);
  if(!enable)pauseAudio=setTimeout(()=>audio.ctx.suspend(),650);
  sound.setAttribute('aria-pressed',enable);
  sound.setAttribute('aria-label',enable?t('关闭环境声','Turn sound off'):t('开启列车环境声','Play the train ambience'));
});
document.addEventListener('visibilitychange',()=>{
  if(!audio||sound.getAttribute('aria-pressed')!=='true')return;
  if(document.hidden)audio.ctx.suspend();else audio.ctx.resume();
});

$$('[data-guess]').forEach(btn=>btn.onclick=()=>{
  $$('[data-guess]').forEach(b=>b.setAttribute('aria-pressed',b===btn));
  const right = btn.dataset.guess === '?';
  const a=$('#answer');
  a.textContent=(right ? t('对，凭合计还不够。','Right. The totals alone cannot decide it. ') :
      btn.dataset.guess === '2' ? t('你猜中了实际结果，但这页还不能证明。','That matches the published result, but the first page cannot prove it. ') :
      t('这是一种可能。仅看第一页，也有其他答案。','That is possible. The first page admits other answers too. '))+
      t('真实明细里，两组都升了。 ','In the published breakdown both shares rose. ');
  const aLink=textNode('a',t('动手换一换','Try the swap'));aLink.href='#swap';a.append(aLink);
});
const sum = row => row.reduce((a,b)=>a+b,0);
const leaders = row => row.map((_,i)=>i).sort((i,j)=>row[j]-row[i]||i-j).slice(0,2).sort((a,b)=>a-b);
const high = row => sum(leaders(row).map(j=>row[j]));
const share = row => 100*high(row)/sum(row);
const rises=(row,old)=>high(row)*sum(old)>high(old)*sum(row);
const fixed=base.map(share);
let currentRows=now;
let chosen=[1,5];
function hover(i,j){
  chosen=[i,j];
  const v=currentRows[i][j];
  $('#hoverread').textContent=t(groups[i]+'旅客 · '+months[j]+' '+num(v)+' 夜，最旺为 '+leaders(currentRows[i]).map(k=>months[k]).join('、')+'。',groups[i]+' · '+months[j]+', '+num(v)+' nights. Top months are '+leaders(currentRows[i]).map(k=>months[k]).join(' and ')+'.');
}
const charts = groups.map((label,i)=>{
  const fig=textNode('div','','chart');
  const head=textNode('div','','chart-top');
  head.append(textNode('h3',label));
  const vals=textNode('div','');
  vals.append(textNode('span',fixed[i].toFixed(3)+'%'),textNode('span','→'),textNode('strong',''));
  head.append(vals);
  const bars=textNode('div','','bars');
  months.forEach((m,j)=>{
    const bar=textNode('button','','bar');
    bar.append(document.createElement('i'),textNode('span',j+1));
    bar.onclick=bar.onmouseenter=bar.onfocus=()=>hover(i,j);
    bars.append(bar);
  });
  fig.append(head,bars);$('#charts').append(fig);
  return {bars:$$('.bar',bars),val:$('strong',vals)};
});
function table(rows){
  const tbl=document.createElement('table');
  const add=(cells,head=false)=>{
    const tr=document.createElement('tr'); cells.forEach((s,i)=>tr.append(textNode(head||!i?'th':'td',s)));tbl.append(tr);
  };
  add([t('月份','Month'),...groups],true);
  months.forEach((name,j)=>add([name,...rows.map(r=>num(r[j]))]));
  add([t('全年','Year'),...rows.map(r=>num(sum(r)))]);
  return tbl;
}
const slider=$('#amount');
function showRows(){
  const k=Number(slider.value);
  $('#amount-out').textContent=num(k);
  const rows=now.map(r=>r.slice());
  rows[1][5]-=k;rows[1][6]+=k;rows[2][5]+=k;rows[2][6]-=k;
  currentRows=rows;
  const dirs=rows.map((r,i)=>rises(r,base[i]));
  $('#world').textContent=k?t('2025 假设表','Hypothetical · 2025'):t('2025 公布值','Published · 2025');
  $('#world').classList.toggle('hypo',!!k);
  rows.forEach((row,i)=>{
    const hi=leaders(row),c=charts[i];
    const delta=share(row)-fixed[i];
    const digits=delta!==0 && Math.abs(delta)<.001?6:3;
    c.val.textContent=share(row).toFixed(digits)+'% '+(dirs[i]?'↑':'↓');
    c.val.className=dirs[i]?'up':'down';
    c.val.title=num(high(row))+' / '+num(sum(row));
    c.bars.forEach((el,j)=>{
      el.firstChild.style.setProperty('--h',(row[j]/Math.max(...now[i],...row)*52)+'px');
      el.classList.toggle('peak',hi.includes(j));
      el.setAttribute('aria-label',groups[i]+' '+months[j]+' '+num(row[j])+t(' 夜',' nights')+(hi.includes(j)?t(' · 旺月',' · peak'):''));
    });
  });
  hover(...chosen);
  $('#swap-note').textContent=k===0?t('原表里，境内旅客 6 月比 7 月多住了 20,733 夜。试着换 12,000 对。','In the published table domestic guests spent 20,733 more nights in June than in July. Try 12,000 pairs.'):
       (dirs[1]&&dirs[2])?t('两组仍然上升。再往右试试。全州曲线始终没动。','Both still rose. Move further right. The overall curve stays put.'):
       (!dirs[1]&&!dirs[2])?t('两组都下降了！对照上面的全州曲线，它和公布表完全相同。','Both fell. Every point on the combined curve is identical to the published table.'):
       dirs[1]?t('境内组又升了，境外组下降。向左退一点试试。','Domestic rose again, foreign fell. Move a little to the left.'):t('境内组已下降，境外组仍上升。再向右一点。','Domestic fell, foreign still rose. Move a little further right.');
  $$('[data-set]').forEach(b=>b.setAttribute('aria-pressed',Number(b.dataset.set)===k));
  $('#monthtable').replaceChildren(table(rows));
  $('#pocket-stats').replaceChildren(...[1,2].map(i=>textNode('span',groups[i]+' '+share(rows[i]).toFixed(4)+'% '+(dirs[i]?'↑':'↓'),dirs[i]?'gold':'teal')));
}
slider.oninput=showRows;
$$('[data-set]').forEach(b=>b.onclick=()=>{slider.value=b.dataset.set;showRows()});
showRows();
months.forEach((label,j)=>{
  const btn=textNode('button','','door');
  btn.append(document.createElement('i'),textNode('span',label));btn.setAttribute('aria-pressed','false');
  $('#doors').append(btn);
  btn.onclick=()=>{
    $$('.door').forEach(b=>b.setAttribute('aria-pressed',b===btn));
    const reveal=$('#clue');
    const h=textNode('strong',label+'　'+groups[1]+' '+num(now[1][j])+'　'+groups[2]+' '+num(now[2][j]));
    const msg=j===6?t('只有 7 月可以。境外 76,707 夜，超过两组都不升时允许的最大值 76,189 夜。至少一组必升，还不能确定是哪组。','Only July does it. Its 76,707 foreign nights exceed 76,189, the largest possible value if neither rose. At least one rose. You cannot yet name it.'):
      t('这个月还不够。有一张假设表，保留这个月的真实答案和所有合计，两组却都下降。','This month cannot settle it. A table exists with this exact answer and the same margins, but both shares lower.');
    reveal.replaceChildren(h,textNode('p',msg));
    const link=textNode('button',j===6?t('展开证明','Unfold the proof'):t('查看这张反例表','See that counterexample'));
    if(j===6) link.onclick=()=>{$('#bound').open=true;$('#bound').scrollIntoView()};
    else link.onclick=()=>{
      const w=j===5?saar.hypothetical_2025.june_fixed:saar.hypothetical_2025.swap_12000;
      const box=textNode('div','','stats');box.append(table(w));
      const caption=textNode('p',t('假设表中，两组最旺两月占比分别为 ','Hypothetical shares for domestic and foreign guests are ')+share(w[1]).toFixed(4)+'% / '+share(w[2]).toFixed(4)+'%'+t('。','.'),'fine');
      link.replaceWith(caption,box);
    };
    reveal.append(link);
  };
});
const caseNames={BE31:t('瓦隆布拉班特','Walloon Brabant'),DE72:t('吉森','Gießen'),DEC0:t('萨尔州','Saarland'),ES64:t('梅利利亚','Melilla'),FRF1:t('阿尔萨斯','Alsace')};
for(const [ix,c] of [null,...screen.cases].entries()){
  const row=document.createElement('tr');
  const cells=!ix?[t('地区','Region'),t('年份','Years'),t('总体','All'),t('本国','D'),t('境外','F')]:
    [caseNames[c.geo],(c.from%100)+'–'+(c.to%100),...c.delta_x100.top2.map(v=>(v>0?'+':'')+v.toFixed(3))];
  cells.forEach((a,i)=>row.append(textNode(i===0||!ix?'th':'td',a)));
  if(c&&c.geo==='DEC0') row.classList.add('current');$('#cases').append(row);
}
$('#fieldcredit').innerHTML='<a href="https://commons.wikimedia.org/wiki/File:Die_Kartoffel,_Sankt-Johanner-Markt_32,_66111_Saarbr%C3%BCcken,_Germany.jpg">Alfvanbeem</a> · 2022-11-01 · <a href="https://creativecommons.org/publicdomain/zero/1.0/">CC0</a>';
