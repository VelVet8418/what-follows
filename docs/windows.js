'use strict';
(()=>{
  const {members,indices,sum,peak,sizes,ALL}=Evidence;
  const {places,pairs}=window.ATLAS;
  const key=p=>p[0]+'-'+p[1];
  const byKey=new Map(pairs.map(p=>[key(p),p]));
  const defaultCase='DEC0-2024', parameters=new URLSearchParams(location.search);
  let pair=byKey.get(parameters.get('pair'))||byKey.get(defaultCase);
  let input=null,data,mask=64,labels,group=null;
  const panel=$('#desk'),source=$('#pair'),rank=$('#rank');
  const name=p=>places[p[0]].name+' · '+p[1]+'–'+(p[1]+1);
  const publicInput=p=>{
    const v=places[p[0]].nights;
    return {baseline:v[p[1]],current:v[p[1]+1]};
  };
  const read=(s,n,lo,hi)=>/^\d+$/.test(s)&&Number(s)>=lo&&Number(s)<=hi?Number(s):n;
  const months=bits=>members(bits).join(t('、',', '));
  const toMask=ids=>ids.reduce((s,m)=>s|(1<<(m-1)),0);
  const monthText=i=>t((i+1)+' 月',['Jan','Feb','Mar','Apr','May','Jun','Jul','Aug','Sep','Oct','Nov','Dec'][i]);
  const priority=p=>p[2][0][0]<0&&Math.min(...p[2][0].slice(1))>0;
  for(const special of [true,false]){
    const g=document.createElement('optgroup');
    g.label=special?t('最旺两月 · 五组反转','Five top-two reversals'):t('其余公开比较','Other public comparisons');
    for(const p of pairs.filter(p=>priority(p)===special).sort((a,b)=>name(a).localeCompare(name(b),'en'))){
      g.append(new Option(name(p)+' · '+p[0],key(p)));
    }
    source.append(g);
  }
  const own=new Option(t('本机输入','Local input'),'local');
  own.disabled=true;own.hidden=true;source.add(own);
  indices.forEach(i=>rank.add(new Option(t((i+1)+' 个月',String(i+1)),String(i+1))));
  const buttons=indices.map(i=>{
    const btn=textNode('button','');
    btn.append(textNode('span',monthText(i)),textNode('span',''));
    btn.onclick=()=>select(mask^(1<<i));
    $('#months').append(btn);return btn;
  });
  const canvas=$('#pattern'),ctx=canvas.getContext('2d');
  const buffer=document.createElement('canvas');
  buffer.width=buffer.height=800;
  const pen=buffer.getContext('2d');
  const code=n=>n^(n>>1),grid=[],lookup=[];
  for(let i=0;i<4096;i++){
    const m=code(i%64)|(code(i>>6)<<6);
    grid.push(m);lookup[m]=i;
  }
  const point=i=>[(i%64)*12+22,(i>>6)*12+22];
  function pattern(){
    pen.clearRect(0,0,800,800);
    for(let i=0;i<4096;i++){
      const [x,y]=point(i);
      if(data.suffices[grid[i]]){
        pen.fillStyle='#ffce72';pen.beginPath();
        pen.moveTo(x,y-4.7);pen.lineTo(x+4.1,y);pen.lineTo(x,y+4.7);
        pen.lineTo(x-4.1,y);pen.closePath();pen.fill();
        pen.fillStyle='#fff3b0';pen.fillRect(x-1.45,y-1.45,2.9,2.9);
      }else{
        pen.beginPath();pen.fillStyle='#59859b';pen.arc(x,y,2.35,0,2*Math.PI);pen.fill();
      }
    }
  }
  function mark(){
    ctx.clearRect(0,0,800,800);ctx.drawImage(buffer,0,0);
    const [x,y]=point(lookup[mask]);
    const glow=ctx.createRadialGradient(x,y,1,x,y,60);
    glow.addColorStop(0,'#f5ffe95c');glow.addColorStop(1,'#a1ffff00');
    ctx.fillStyle=glow;ctx.fillRect(x-61,y-61,122,122);
    ctx.strokeStyle='#071827';ctx.lineWidth=8;ctx.beginPath();ctx.arc(x,y,14,0,Math.PI*2);ctx.stroke();
    ctx.strokeStyle='#fffae9';ctx.lineWidth=4;ctx.stroke();
    ctx.fillStyle='#fffded';ctx.fillRect(x-3.5,y-3.5,7,7);
    $('#plotindex').textContent=t('第 '+num(lookup[mask]+1)+' 点','Point '+num(lookup[mask]+1));
  }
  function cell(e){
    const r=canvas.getBoundingClientRect();
    const at=x=>Math.max(0,Math.min(63,Math.floor((x*800-16)/12)));
    return grid[at((e.clientX-r.left)/r.width)+64*at((e.clientY-r.top)/r.height)];
  }
  canvas.onclick=e=>select(cell(e));
  canvas.onpointermove=e=>{
    if(e.pointerType==='touch')return;
    const m=cell(e);
    $('#plotindex').textContent=(data.suffices[m]?'◆ ':'· ')+(months(m)||t('空集','None'));
  };
  canvas.onpointerleave=mark;
  function makeRow(el,values,header=false){
    const tr=document.createElement('tr');
    values.forEach((v,k)=>{
      const cell=textNode(header||!k?'th':'td',v);
      if(header||!k)cell.scope=header?'col':'row';
      tr.append(cell);
    });
    el.append(tr);return tr;
  }
  function distribution(){
    const tab=$('#dist');tab.replaceChildren();
    const groups=Array(13).fill(0);
    sizes.forEach(n=>groups[n]++);
    makeRow(tab,[t('公开月数','Shown'),...groups.map((_,i)=>i)],true);
    makeRow(tab,[t('所有选法','All sets'),...groups]);
    makeRow(tab,[t('足够','Sufficient'),...data.counts]);
    $('#proved').textContent=num(data.answers.length);
  }
  function updateURL(){
    const u=new URL(location.href);
    // Local values are never serialized to a URL, even in a fragment.
    u.search='';
    if(en)u.searchParams.set('lang','en');
    else if(parameters.get('lang')==='zh')u.searchParams.set('lang','zh');
    if(!input){
      u.searchParams.set('pair',key(pair));u.searchParams.set('h',data.h);u.searchParams.set('mask',mask);
      const map=new URL('atlas.html',location.href);
      map.searchParams.set('pair',key(pair));
      if(en)map.searchParams.set('lang','en');
      map.searchParams.set('rule',[1,2,3].includes(data.h)?'top'+data.h:'top2');map.hash='explore';
      $('#map').href=map.href;
      $('#registry').href='records.html?pair='+key(pair)+'&mask='+mask+(en?'&lang=en':'')+'#reader';
      $('#map').textContent=data.h<=3?t('在星图里看这组比较 →','See this pair in the atlas →'):t('在星图里看最旺两月 →','See the top two in the atlas →');
    }
    try{history.replaceState(null,'',u.href)}catch{}
    u.hash='desk';$('#perma').href=u.href;
    $('#privacy').hidden=!input;
    $('#map').hidden=$('#registry').hidden=$('#perma').hidden=!!input;
  }
  function refresh(h,chosen){
    data=Evidence.analyze({...(input||publicInput(pair)),h});
    labels=input?t(['甲组','乙组'],['Row A','Row B']):t(['境内组','境外组'],['Domestic','Foreign']);
    own.hidden=own.disabled=!input;
    source.value=input?'local':key(pair);
    rank.value=h;
    $('#context').textContent=input?t('本机输入 · 未核验来源','Local input · unverified source'):'Eurostat · '+pair[0]+' · '+pair[1]+'–'+(pair[1]+1);
    $('#where').textContent=input?t('你的表','Your table'):places[pair[0]].name;
    $('#claim').textContent=t('只看你选中的月份，能证明两组各自最旺的 '+h+' 个月占全年的比重都上升了吗？','Can your selected months prove that the annual share of the top '+h+(h===1?' month':' months')+' rose for each group?');
    $('#frompublic').disabled=!!input;
    pattern();distribution();select(chosen);
  }
  function select(chosen){
    mask=chosen;group=null;
    const ok=!!data.suffices[mask],all=data.answers.length;
    const additions=data.extra(mask);
    const v=$('#verdict'),reason=$('#reason'),extra=$('#extras'),choices=$('#suggestions');
    const n=sizes[mask];
    $('#selected').textContent=t('已公开 '+n+' 个月',n+(n===1?' month shown':' months shown'));
    buttons.forEach((b,i)=>{
      const show=!!(mask&(1<<i));
      b.setAttribute('aria-pressed',show);
      $('span:last-child',b).textContent=show?'◆':'·';
      b.setAttribute('aria-label',monthText(i)+(show?t('，已公开',', shown'):t('，未公开',', hidden')));
    });
    $('#shortest').disabled=!all;
    $('#clear').disabled=!mask;
    v.classList.toggle('gold',ok);
    v.textContent=ok?t('够了，两组都上升。','Enough. Both rose.'):all?t('还不能确定。','There is still room for doubt.'):t('原表就不满足。','The actual table fails the test.');
    const fail=[0,1].filter(i=>data.floors[i][mask]<=data.caps[i]);
    const who=fail.map(i=>labels[i]).join(t('、',' and '));
    if(ok){
      const drop=indices.filter(i=>(mask&(1<<i))&&data.suffices[mask^(1<<i)]);
      reason.textContent=drop.length?t('证据还可缩短。例如去掉 '+monthText(drop[0])+'，两组仍都能证实。','You can still remove '+monthText(drop[0])+' and prove both rises.'):
        t('再去掉其中任何一个月，都能找到反例。','Dropping any one of these months lets a counterexample through.');
    }else if(!all){
      const original=[0,1].filter(i=>data.observed[i]<=data.caps[i]).map(i=>labels[i]).join(t('、',' and '));
      reason.textContent=t(original+'的占比没有上升。即使公开全部月份，也不能证明两组都升。','No strict rise in '+original+'. Seeing all twelve months cannot prove both rose.');
    }else if(fail.length>1){
      reason.textContent=t('两组各自都能找到不升的反例。这两个反例可以是不同的表。','Either group can fail to rise in some compatible table. The two tables may differ.');
    }else reason.textContent=t('可以构造一张表，让'+who+'的占比没有上升。','One compatible table shows no rise for '+who+'.');
    $('#limits').replaceChildren();
    for(const g of [0,1]){
      const box=textNode('div','');
      const floor=data.floors[g][mask],passes=floor>data.caps[g];
      const txt=num(floor)+(passes?' > ':' ≤ ')+num(data.caps[g]);
      box.append(textNode('span',labels[g]),textNode('strong',txt),textNode('span',passes?t('必升','Rises'):t('可不升','May not rise')));
      box.classList.toggle('passed',passes);$('#limits').append(box);
    }
    $('#limits').append(textNode('p',t('每行比较「能达到的最低旺季夜数」与「不升时的上限」。','Each line compares the lowest possible peak count with the cap for no rise.'),'fine'));
    $('#see').textContent=ok||!all?t('核对原表 ↓','Check the table ↓'):t('打开反例表 ↓','See a counterexample ↓');
    const complete=$('#complete');
    complete.hidden=!!ok||!all;
    if(!complete.hidden){
      complete.textContent=t('再公开 '+sizes[additions[0]]+' 个月','Reveal '+sizes[additions[0]]+' more');
      complete.onclick=()=>select(mask|additions[0]);
    }
    choices.replaceChildren();
    extra.textContent=!all?t('原表不满足命题，任何组合都不够。','No set works on this input.'):ok?t('不必再多看了。','No further answers needed.'):
      t('最少还要 '+sizes[additions[0]]+' 个月。共有 '+additions.length+' 种同样短的补法。','At least '+sizes[additions[0]]+' more. The number of equally short choices is '+additions.length+'.');
    if(!ok&&all){
      for(const a of additions.slice(0,24)){
        const b=textNode('button','+ '+months(a));
        b.onclick=()=>{select(mask|a);panel.scrollIntoView()};choices.append(b);
      }
      if(additions.length>24)extra.textContent+=t('这里列出前 24 种，下载可看全部。','Showing 24. The download lists all.');
    }
    mark();updateURL();ledger();
  }
  function ledger(){
    const fails=[0,1].filter(i=>data.floors[i][mask]<=data.caps[i]);
    const useCounter=!!fails.length&&data.answers.length>0;
    if(!fails.includes(group))group=fails[0];
    const counter=useCounter?data.counterexample(group,mask):null;
    const pick=$('#switch');pick.replaceChildren();
    if(useCounter&&fails.length>1){
      for(const g of fails){
        const b=textNode('button',labels[g]+t('不升',' can fail'));
        b.onclick=()=>{group=g;ledger();$('#switch button[aria-pressed=true]').focus({preventScroll:true})};
        b.setAttribute('aria-pressed',group===g);pick.append(b);
      }
    }
    pick.hidden=!pick.children.length;
    $('#caption').textContent=counter?t('同一份回答，两张表。','Same answers. Two tables.'):t('逐月核对。','Check each month.');
    $('#explain').textContent=counter?t('在假设表中，'+labels[group]+'的旺季夜数只有 '+num(data.floors[group][mask])+'。每月合计、两组全年总量和金色行的明细都保留了。','In the hypothetical table the peak for '+labels[group]+' is only '+num(data.floors[group][mask])+'. Every monthly total, both annual totals and the details in gold stay fixed.'):
      data.answers.length?t('只保留金色行的明细和已知合计，两组能达到的最低值也都高于各自上限。','Even at the smallest possible peak count allowed by the gold rows and known margins, each group clears its own cap.'):
      t('下面给出完整的前后两年数据，直接核对哪一组没有上升。','Here are both years in full. Check which group fails to rise.');
    const table=$('#ledger');table.replaceChildren();
    const old=input?t('基期','Before'):pair[1],now=input?t('当期','After'):pair[1]+1;
    const groups=[...data.baseline,...data.current,...(counter||[])];
    const headings=[old,now,...(counter?[t('假设','Hypothetical')]:[])].flatMap(name=>labels.map(l=>name+' '+l));
    makeRow(table,[t('月份','Month'),t('当期合计','Later total'),...headings],true);
    for(let i=0;i<12;i++){
      const r=makeRow(table,[monthText(i),num(data.limit[i]),...groups.map(a=>num(a[i]))]);
      r.classList.toggle('kept',!!(mask&(1<<i)));
    }
    makeRow(table,[t('全年','Year'),num(sum(data.total)),...groups.map(a=>num(sum(a)))]);
    makeRow(table,[t('旺季','Peak'),'—',...groups.map(a=>num(peak(a,data.h)))]);
    makeRow(table,[t('占比','Share'),'—',...groups.map(a=>(peak(a,data.h)*100/sum(a)).toFixed(5)+'%')]);
    $('#exhibit').textContent=(input?t('本机提供的数据','Local data'):name(pair)+' · Eurostat')+t('　单位为夜。金色标注已选月份。窄屏可左右滑动。',' · Guest-nights. Gold marks the chosen months. Scroll sideways if needed.');
    $('#ledgernote').textContent=t('每组自行选取最旺的 '+data.h+' 个月，无需连续。占比仅作显示，比较使用精确计数。','Each row selects its own top '+data.h+' months. They may be nonconsecutive. Shares are rounded for display only.');
  }
  $('#clear').onclick=()=>select(0);
  $('#ten').onclick=()=>select(ALL^(1<<6)^1);
  $('#july').onclick=()=>select(64);
  $('#shortest').onclick=()=>select(data.minimal[0]);
  source.onchange=()=>{pair=byKey.get(source.value);input=null;refresh(data.h,mask)};
  rank.onchange=()=>refresh(Number(rank.value),mask);
  $('#saar').onclick=()=>{pair=byKey.get(defaultCase);input=null;refresh(2,224);panel.scrollIntoView()};
  function download(suffix,value){
    const link=document.createElement('a');
    link.download='What-Follows-'+(input?'local':key(pair))+'-'+suffix+'.json';
    link.href=URL.createObjectURL(new Blob([JSON.stringify(value,null,2)+'\n'],{type:'application/json'}));
    document.body.append(link);link.click();link.remove();setTimeout(()=>URL.revokeObjectURL(link.href),5000);
  }
  const form=()=>({baseline:data.baseline,current:data.current,h:data.h,known:members(mask)});
  $('#saveinput').onclick=()=>download('input',form());
  $('#save').onclick=()=>download('audit',{
    format:'What Follows? retrospective certificate v1',
    source:input?'Local input, unverified':{provider:'Eurostat TOUR_OCC_NIN2M',region:pair[0],baseline:pair[1],current:pair[1]+1,
      rows:['DOM','FOR'],accessed:'2026-12-20',url:'https://doi.org/10.2908/TOUR_OCC_NIN2M',
      changes:'Screening and calculations by What Follows? Eurostat is not responsible for these results.'},
    question:'Do all nonnegative integer tables with these margins and chosen observations imply strict peak share increases for both groups?',
    input:form(),peak_caps_for_no_rise:data.caps,reported_peaks:data.observed,
    lowest_peaks_separately:data.floors.map(a=>a[mask]),
    certified:!!data.suffices[mask],sufficient_sets:data.answers.length,
    sufficient_counts_by_size_0_to_12:[...data.counts],
    all_inclusion_minimal_sets:data.minimal.map(members),
    all_shortest_additions:data.extra(mask).map(members),
    hypothetical_tables_preventing_rise_by_row:[0,1].map(g=>data.counterexample(g,mask)),
    method:GH+'/blob/main/tourism/QUESTIONS.md'
  });
  const example={baseline:[[2,2,2,2,2,2,2,2,2,2,2,2],[2,2,2,2,2,2,2,2,2,2,2,2]],current:[[4,0,4,0,4,0,4,0,4,0,4,0],[0,4,0,4,0,4,0,4,0,4,0,4]],h:2,known:[]};
  const fill=v=>{
    $('#input').value=['{',' "baseline": '+JSON.stringify(v.baseline)+',',' "current": '+JSON.stringify(v.current)+',',' "h": '+v.h+', "known": '+JSON.stringify(v.known),'}'].join('\n');
    $('#error').textContent='';
  };
  $('#example').onclick=()=>fill(example);fill(example);
  $('#frompublic').onclick=()=>fill(form());
  $('#try-own').onclick=()=>$('#local').open=true;
  if(location.hash==='#local')$('#local').open=true;
  $('#apply').onclick=()=>{
    let d;
    try{d=Evidence.decode($('#input').value)}
    catch(e){
      const hints={
        table:t('需要两张表，每张两行，各行 12 个非负整数，总和大于零。每格不超过 1 万亿。','Each table needs two rows of 12 whole nonnegative counts, each at most one trillion. Every row total must be positive.'),
        h:t('h 应为 1 至 12 的整数。','Use an integer from 1 to 12 for h.'),
        known:t('known 应列出不重复的 1 至 12 月编号。','Use distinct month indices from 1 to 12 for known.'),
        fields:t('只接受 baseline、current、h、known，每个字段至多一次。','Use only baseline, current, h and known, at most once each.')
      };
      $('#error').textContent=hints[e.message]||t('请检查 JSON 语法，只接受以十进制数码书写的非负整数。','Check the JSON. Use only nonnegative integers written in decimal digits.');
      return;
    }
    $('#error').textContent='';input=d;refresh(d.h,toMask(d.known));panel.scrollIntoView();
  };
  refresh(read(parameters.get('h'),2,1,12),read(parameters.get('mask'),64,0,ALL));
})();
