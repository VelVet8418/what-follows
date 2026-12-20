'use strict';
(() => {
  const SP=window.TIROL;
  const hero=$('#crossing'), lens=$('.view');
  const scene=[$('#winter'),$('#summer')];
  const reduced=document.documentElement.classList.contains('still');
  const jump=(el)=>el.scrollIntoView({behavior:reduced?'instant':'smooth',block:'start'});
  const anchor=(name,href)=>{
    const a=textNode('a',name);
    a.href=href;a.target='_blank';a.rel='noopener';return a;
  };
  function credit(photo,whole=false){
    const frag=document.createDocumentFragment();
    frag.append(photo.author,' · ',anchor(photo.license,photo.license_url),' · ',
      anchor(whole?photo.title:t('来源','Source'),photo.url));
    return frag;
  }
  let summer=null,manual=0,ticking=false;
  for(let i=0;i<73;i++)$('#rulemarks').append(document.createElement('i'));
  function curtain(x){
    const s=Math.min(1,Math.max(0,x));
    hero.style.setProperty('--advance',s*100+'%');
    hero.style.setProperty('--shine',Math.sin(s*Math.PI));
    if(summer===(s>=.5))return;
    summer=s>=.5;
    const photo=SP[summer?3:2];
    scene.forEach((img,i)=>img.setAttribute('aria-hidden',String(i!==Number(summer))));
    $('#stop').textContent='AT33　/　Tirol　·　'+(summer?'Zirl':'Seefeld');
    $('#scene-caption').textContent=summer?
      t('从七月开始算，最旺两月的住宿占比下降了 1.3400 个百分点。','Start both years in July. The peak share falls by 1.3400 percentage points.'):
      t('蒂罗尔，2023 到 2024 年。最旺两月的住宿占比上升了 0.5923 个百分点。','Tyrol, 2023 to 2024. The share of nights in the busiest two months rose by 0.5923 percentage points.');
    $('#season').textContent=summer?t('回到一月　←','← Back to January'):t('开往七月　→','Ride to July →');
    $('#hero-credit').replaceChildren(photo.date,'　',credit(photo));
  }
  function travel(){
    ticking=false;
    const track=hero.offsetHeight-lens.offsetHeight;
    if(track<2 || reduced){curtain(manual);return}
    const distance=-hero.getBoundingClientRect().top;
    curtain((distance/track-.12)/.74);
  }
  function tick(){
    if(!ticking){ticking=true;requestAnimationFrame(travel)}
  }
  $('#season').onclick=()=>{
    manual=summer?0:1;
    const track=hero.offsetHeight-lens.offsetHeight;
    if(track<2 || reduced){curtain(manual);return}
    scrollTo({top:hero.getBoundingClientRect().top+scrollY+manual*track,behavior:'smooth'});
  };
  const spreads=[t('因斯布鲁克','Innsbruck'),t('沿着铁路','The railway'),t('基希贝格','Kirchberg'),t('屋檐下','Under the eaves')];
  function showPair(i){
    const box=$('#photos');box.replaceChildren();
    $$('#spreads button').forEach((b,j)=>b.setAttribute('aria-pressed',String(j===i)));
    for(const photo of SP.slice(2*i,2*i+2)){
      const fig=document.createElement('figure');
      const frame=anchor('','photos/tirol/'+photo.file);
      const img=document.createElement('img');
      img.loading='lazy';img.src=frame.href;img.alt=t(photo.zh,photo.en);
      img.width=photo.width;img.height=photo.height;
      const cap=document.createElement('figcaption');
      const full=textNode('p','','credit');full.append(credit(photo,true));
      cap.append(textNode('span',photo.date+'　'+photo.place),textNode('p',img.alt),full);
      frame.append(img);fig.append(frame,cap);box.append(fig);
    }
  }
  $('#spreads').classList.add('controls');
  spreads.forEach((name,i)=>{
    const b=textNode('button',name);b.dataset.spread=i;b.onclick=()=>showPair(i);
    $('#spreads').append(b);
  });
  showPair(0);travel();
  addEventListener('scroll',tick,{passive:true});addEventListener('resize',tick);
  // The photographs do not enter the computation.
  const Calc=SeasonCalc;
  const names=[t('总体','Overall'),t('境内组','Domestic'),t('境外组','Foreign')];
  const geo=Calc.cohorts(window.ATLAS).sort((a,b)=>a.name.localeCompare(b.name,'en')||b.y-a.y);
  const byId=new Map(geo.map(p=>[p.id,p]));
  const url=new URL(location.href);
  const param=name=>url.searchParams.get(name);
  let place=byId.get(param('triple'))||byId.get('AT33-2023');
  let k=Number(param('month'))-1;
  if(!Number.isInteger(k)||k<0||k>11)k=0;
  let row=Number(param('row'));
  if(!Number.isInteger(row)||row<0||row>2)row=0;
  let align=param('align')==='end'?'end':'start';
  let rule=param('rule')==='adjacent2'?'adjacent2':'top2';
  const abbr='Jan Feb Mar Apr May Jun Jul Aug Sep Oct Nov Dec'.split(' ');
  const full='January February March April May June July August September October November December'.split(' ');
  const month=i=>t((i+1)+' 月',abbr[i]);
  const startLabel=i=>t('从 '+(i+1)+' 月开始','From '+full[i]);
  const date=i=>Calc.month(12*place.y+i);
  const delta=v=>{
    if(!v)return '0.0000';
    return (v>0?'+':'−')+(Math.abs(v)<.00005?Math.abs(v).toPrecision(2):Math.abs(v).toFixed(4));
  };
  const arrows=list=>list.map(x=>x.sign>0?'↑':x.sign<0?'↓':'=').join(' ');
  const choose=$('#cohort');
  for(const p of geo)choose.append(new Option(p.name+'　'+p.geo+'　·　'+p.y+' – '+(p.y+2),p.id));
  const colors=['#85d2cb','#f7c980'];
  const svg=$('#sky');
  const polar=(m,r)=>[Math.sin(m*Math.PI/6)*r,-Math.cos(m*Math.PI/6)*r];
  function draw(result){
    // Each angular slot is a calendar month, even when the boundary crosses December.
    const shapes=[];
    function item(tag,obj,value){
      const node=document.createElementNS('http://www.w3.org/2000/svg',tag);
      for(const [k,v] of Object.entries(obj))node.setAttribute(k,v);
      if(value!==undefined)node.textContent=value;
      shapes.push(node);
    }
    function circle(r,stroke,width=1,fill='none'){
      item('circle',{r,stroke,'stroke-width':width,fill});
    }
    function radial(m,r1,r2,stroke,width=1){
      const [x1,y1]=polar(m,r1),[x2,y2]=polar(m,r2);
      item('line',{x1,y1,x2,y2,stroke,'stroke-width':width,'stroke-linecap':'round'});
    }
    circle(218,'#45717c');circle(213,'#416776',.7);
    circle(108,'#ad9d77');circle(101,'#4f6269',1,'#091e36');circle(96,'#3e555d',.6);
    for(let i=0;i<120;i++)radial(i/10,208,i%10===0?218:i%5===0?214:211,i%10===0?'#efc386':'#718c90',i%10===0?1.7:1);
    for(let i=0;i<12;i++){
      radial(i+.5,111,204,'#71969d44');
      const [x,y]=polar(i,240);
      if(i===k)item('circle',{cx:x,cy:y,r:20,fill:'#f6ca81'});
      item('text',{x,y,fill:i===k?'#102840':'#d6e1e2'},month(i));
    }
    const chosen=place.rows[row];
    const max=Math.max(...chosen);
    [result.a,result.b].forEach((period,j)=>{
      for(let i=period.offset;i<period.offset+12;i++){
        const h=117+chosen[i]/max*74;
        const angle=i%12+(j===0?-.093:.093);
        if(chosen[i]>0)radial(angle,116,h,colors[j],7);
        if(period.indices.includes(i)){
          const [x,y]=polar(angle,h+9);
          item('path',{d:'M-4.5,0 L0,-5.5 L4.5,0 L0,5.5 Z',fill:colors[j],transform:'translate('+x+','+y+') rotate('+(30*angle)+')'});
        }
      }
    });
    const [x,y]=polar(k,109);
    item('path',{d:'M-7,3 L0,-13 L7,3 Z',fill:'#f7c980',transform:'translate('+x+','+y+') rotate('+(30*k)+')'});
    svg.replaceChildren(...shapes);
    $('#starts').textContent=startLabel(k);
    $('#difference').textContent=delta(result.pp);
    const bezel=$('#bezel');
    bezel.setAttribute('aria-valuenow',k+1);
    bezel.setAttribute('aria-valuetext',startLabel(k));
  }
  function spans(result){
    $('#pair').replaceChildren();
    const series=place.rows[row];
    const slots=new Array(36).fill(null);
    [result.a,result.b].forEach((p,i)=>{
      const block=document.createElement('div');
      block.append(textNode('span',date(p.offset)+'　–　'+date(p.offset+11)),
        textNode('strong',(100*p.nights/p.denominator).toFixed(4)+'%'),
        textNode('p',p.indices.map(date).join('  +  ')),
        textNode('p',num(p.nights)+' / '+num(p.denominator)+t(' 夜',' guest-nights')));
      $('#pair').append(block);
      for(let n=0;n<12;n++)slots[p.offset+n]={i,peak:p.indices.includes(p.offset+n)};
    });
    const max=Math.max(...series);
    const rail=$('#timeline');
    rail.replaceChildren(...series.map((count,i)=>{
      const col=document.createElement('div');
      if(slots[i]){
        col.style.setProperty('--col',colors[slots[i].i]);
        col.classList.toggle('mark',slots[i].peak);
      }
      col.style.height=100*count/max+'%';
      col.title=date(i)+' · '+num(count);
      return col;
    }));
    $('#years').replaceChildren(...[0,1,2].map(y=>textNode('span',place.y+y)));
    $('#window-caption').textContent=place.name+'　·　'+names[row];
    const tab=$('#observed'),head=document.createElement('tr');
    head.append(...[t('月份','Month'),...names,t('选中时段','Window')].map(s=>textNode('th',s)));
    tab.replaceChildren(head);
    for(let i=0;i<36;i++){
      const tr=document.createElement('tr'),sel=slots[i];
      if(sel)tr.className=sel.i?'encb':'enca';
      tr.append(textNode('th',date(i)),...place.rows.map(r=>textNode('td',num(r[i]))),
        textNode('td',sel?(sel.i?'II':'I')+(sel.peak?'　◆ '+names[row]:''):'—'));
      tab.append(tr);
    }
  }
  const surveys=new Map();
  function across(){
    const index=align+'/'+rule;
    if(!surveys.has(index))surveys.set(index,Calc.compare(geo,rule,align));
    const stats=surveys.get(index);
    const now=stats.starts[k], jan=stats.starts[0];
    const p=geo.length;
    $('#scope').textContent=t('在 '+p+' 组有完整三年记录的比较里，'+
      (k===0?'一月是基准。拨到七月，仍有 '+stats.starts[6].all+' 组':'从 '+(k+1)+' 月起算，有 '+now.all+' 组')+
      '与自然年判断完全相同。总体、境内组、境外组，三个升降方向都要对得上。',
      'For '+p+' comparisons with three complete years, '+
      (k===0?'a July start retains all three January directions in '+stats.starts[6].all: 'a '+full[k]+' start retains all three January directions in '+now.all)+
      '. We check the overall share and both residence groups.');
    $('#stable').textContent=t('把十二个起点全试一遍，三个方向一直不变的有 '+stats.unanimous+' 组。只看总体，有 '+stats.steadyTotal+' 组始终不变。',
      'Across all twelve starts, '+stats.unanimous+' comparisons keep all three directions and '+stats.steadyTotal+' keep the overall direction.');
    $('#switches').textContent=t('有 '+stats.any+' 组至少有一次像萨尔州那样反转。十二次都反转的有 '+stats.always+' 组。',
      stats.any+' show the Saarland pattern for at least one start. '+stats.always+' show it for every start.');
    $('#cohort-rule').textContent= t('当前口径　','Showing　')+
      (align==='start'?t('按起始年对齐','Same start years'):t('按结束年对齐','Same end years'))+' · '+
      (rule==='top2'?t('任意两月','Any two months'):t('相邻两月','Two consecutive months'))+'　'+
      t('这里同时比较三条序列。','All three series are included.');
    const chart=$('#bars');
    if(!chart.children.length){
      for(let i=0;i<12;i++){
        const bar=textNode('button','');
        const band=textNode('i','');band.append(textNode('b',''));
        bar.append(textNode('span',month(i)),band,textNode('span',''));
        bar.onclick=()=>setMonth(i);
        chart.append(bar);
      }
    }
    stats.starts.forEach((s,i)=>{
      const b=chart.children[i];
      b.setAttribute('aria-pressed',String(i===k));
      $('b',b).style.width=(100*s.all/p)+'%';
      b.lastElementChild.textContent=s.all;
    });
    $('#cases').textContent=k===0?
      t('一月起算，有 '+jan.reverse.length+' 组反转。','January has '+jan.reverse.length+' reversals.'):
      t('一月起算有 '+jan.reverse.length+' 组，'+(k+1)+' 月起算有 '+now.reverse.length+' 组，两边都出现的有 '+now.retained+' 组。',
        'January has '+jan.reverse.length+' and '+full[k]+' has '+now.reverse.length+'. Both lists include '+now.retained+' in common.');
    $('#try').replaceChildren(...now.reverse.map(id=>{
      const p=byId.get(id);
      const q=textNode('button',p.name+' · '+dateFor(p,k));
      q.onclick=()=>{place=p;row=0;update();jump($('#dial'))};
      return q;
    }));
    $('#excluded').textContent=align==='start'?
      t('固定起始年，原样本有 240 组到达 2025 年右端点，没有下一年可接。另有 5 组缺少所需行。余下 891 组，涉及 244 个地区代码。一月也用这 891 组，所以任取两月时有 2 例反转。',
        'With the same start years, 240 comparisons reach the 2025 endpoint and five lack a required row. This leaves 891 across 244 region codes. January uses this subset too, with two reversals for the unrestricted pair.'):
      t('固定结束年，原样本有 211 组到达 2020 年左端点。另有 8 组缺行，26 组有状态标记。余下 891 组覆盖 244 个代码。一月任取两月时，原来的 5 例反转都保留。',
        'With the same end years, 211 comparisons reach the 2020 boundary. Eight lack rows and 26 have flags. This leaves 891 across 244 codes. All five original January reversals remain under the unrestricted pair rule.');
  }
  const year0=p=>p.y+Number(align==='end');
  const dateFor=(p,m)=>Calc.month(12*(m===0?year0(p):p.y)+m);
  function links(){
    const link=new URL(location.href);
    for(const [key,value] of Object.entries({triple:place.id,month:k+1,rule,row,align}))link.searchParams.set(key,value);
    link.hash='dial';$('#permalink').href=link.href;
    const origin=new URL('atlas.html',location.href);
    origin.searchParams.set('pair',place.geo+'-'+year0(place));
    origin.searchParams.set('rule',rule);
    if(en)origin.searchParams.set('lang','en');
    $('#origin').href=origin.href;
  }
  function update(){
    choose.value=place.id;
    for(const [key,value] of [['row',row],['align',align],['peak',rule],['set-month',k]]){
      const a='data-'+key;
      $$('['+a+']').forEach(b=>b.setAttribute('aria-pressed',String(b.getAttribute(a)===String(value))));
    }
    const yr=year0(place);
    $('#alignment').textContent=t('自然年基准　','Calendar reference　')+yr+' → '+(yr+1)+t('。 ','. ')+
      (align==='start'?t('其余窗口在这两年分别开始。','The other windows begin in those two years.'):
        t('其余窗口在这两年分别结束。','The other windows end in those two years.'));
    const current=Calc.evaluate(place,rule,align,k);
    const jan=Calc.evaluate(place,rule,align,0);
    draw(current[row]);spans(current[row]);
    $('#comparison').textContent=t('自然年三个方向','January directions')+'　'+arrows(jan)+'　 /　'+month(k)+
      '　'+arrows(current)+'　'+t('依次为总体、境内组、境外组。图中每条线以三年内最高的单月住宿夜数为共同刻度。',
      'Overall, domestic, foreign. Bar lengths use the same three-year monthly maximum for the selected series.');
    links();across();
  }
  function setMonth(index){
    k=(index+12)%12;
    update();
  }
  function jumpTo(id,alignment){
    place=byId.get(id);k=0;align=alignment;rule='top2';row=0;update();
  }
  choose.onchange=()=>{place=byId.get(choose.value);update()};
  $('#tirol').onclick=()=>jumpTo('AT33-2023','start');
  $('#saarland').onclick=()=>jumpTo('DEC0-2023','end');
  $$('[data-row]').forEach(b=>b.onclick=()=>{row=+b.dataset.row;update()});
  $$('[data-peak]').forEach(b=>b.onclick=()=>{rule=b.dataset.peak;update()});
  $$('[data-align]').forEach(b=>b.onclick=()=>{align=b.dataset.align;update()});
  $$('[data-set-month]').forEach(b=>b.onclick=()=>setMonth(+b.dataset.setMonth));
  $('#earlier').onclick=()=>setMonth(k-1);
  $('#later').onclick=()=>setMonth(k+1);
  $('#save').onclick=()=>{
    const data=Calc.exportView(place,rule,align);
    const a=document.createElement('a');
    a.href=URL.createObjectURL(new Blob([JSON.stringify(data,null,2)+'\n'],{type:'application/json'}));
    a.download='What-Follows-calendar-'+place.id+'-'+align+'-'+rule+'.json';
    document.body.append(a);a.click();a.remove();
    setTimeout(()=>URL.revokeObjectURL(a.href),5000);
  };
  const handle=$('#bezel');
  handle.onkeydown=e=>{
    const g={ArrowLeft:k-1,ArrowDown:k-1,ArrowRight:k+1,ArrowUp:k+1,Home:0,End:11,PageUp:k+3,PageDown:k-3};
    if(!Object.hasOwn(g,e.key))return;
    e.preventDefault();setMonth(g[e.key]);
  };
  function rotate(e){
    const r=handle.getBoundingClientRect();
    const x=e.clientX-r.left-r.width/2,y=e.clientY-r.top-r.height/2;
    if(Math.hypot(x,y)<r.width*.2)return;
    const n=Math.round(Math.atan2(x,-y)*6/Math.PI+12)%12;
    if(n!==k)setMonth(n);
  }
  handle.onpointerdown=e=>{
    if(!e.isPrimary || e.button!==0)return;
    handle.setPointerCapture(e.pointerId);rotate(e);
  };
  handle.onpointermove=e=>{if(handle.hasPointerCapture(e.pointerId))rotate(e)};
  handle.onpointerup=e=>{if(handle.hasPointerCapture(e.pointerId))handle.releasePointerCapture(e.pointerId)};
  // A finger can turn the outer ring or scroll the page from the centre.
  let rim=false;
  handle.addEventListener('touchstart',e=>{
    const r=handle.getBoundingClientRect(),pt=e.touches[0];
    rim=e.touches.length===1 && Math.hypot(pt.clientX-r.left-r.width/2,pt.clientY-r.top-r.height/2)>r.width*.32;
  },{passive:true});
  handle.addEventListener('touchmove',e=>{
    if(rim && e.touches.length===1 && e.cancelable){e.preventDefault();rotate(e.touches[0])}
  },{passive:false});
  $('#crossing a[href="#dial"]').addEventListener('click',()=>{jumpTo('AT33-2023','start');setMonth(summer?6:0)});
  update();
})();
