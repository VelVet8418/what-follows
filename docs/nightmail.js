/* Second letter on three synthetic thirteen-column ledgers. */
(()=>{
  'use strict';
  const params=new URLSearchParams(location.search);
  const unique=k=>params.getAll(k).length<=1;
  const book=params.get('units');
  const ready=unique('units')&&['1','2','3'].includes(book);
  let units=ready?Number(book):1;
  let game=thirteenColumns(units);
  const raw=params.get('letter');
  const restore=ready&&unique('letter')&&game.valid(raw);
  let list=restore?[...raw].sort().join(''):'';
  let posted=restore&&unique('sent')&&params.get('sent')==='1';
  let result,link,offset=0;
  const titles=t(['逐次问','两封信','固定清单'],['One by one','Two letters','Fixed list']);
  const counts=[[7621525,41],[5547784,36],[4011983,31]];
  const name=i=>game.letters[i];
  const pairAt=(row,i)=>[row.home[i],row.abroad[i]];
  const add=textNode;
  function read(q){
    q.focus({preventScroll:true});
    q.scrollIntoView({block:'start'});
  }
  const volumes=$$('#volumes button');
  volumes.forEach(b=>b.onclick=()=>{
    units=Number(b.dataset.unit);
    game=thirteenColumns(units);
    showBook();
  });
  const buttons=[...game.letters].map(k=>{
    const b=add('button','');
    b.append(add('span',k),add('strong',''),add('span',''));
    b.dataset.column=k;
    b.onclick=()=>{
      if(posted||!game.free.includes(k))return;
      const next=list.includes(k)?list.replace(k,''):[...list+k].sort().join('');
      if(game.valid(next)){list=next;render()}
    };
    $('#parcels').append(b);
    return b;
  });
  function showBook(active=true){
    volumes.forEach(b=>b.setAttribute('aria-pressed',Number(b.dataset.unit)===units));
    const {secondTotal,costs}=game, gap=costs[1]-costs[0];
    $('#balance').textContent=t('境外组 '+secondTotal+' 夜。两封信比逐次问多花 '+gap+' 枚。',
      secondTotal+' nights from abroad. Two letters cost '+gap+' extra '+(gap===1?'stamp.':'stamps.'));
    const [n,yes]=counts[units-1];
    $('#census').textContent=t('合成账本 · '+num(n)+' 种分配，'+yes+' 种达标。',
      'Synthetic ledger · '+yes+' of '+num(n)+' allocations pass.');
    $('#tariffs').replaceChildren(...costs.map((cost,i)=>{
      const row=add('div','');
      const strip=add('span','','roll');
      strip.setAttribute('aria-hidden','true');
      for(let n=0;n<cost;n++)strip.append(add('i','1'));
      row.append(add('span',titles[i]),strip,add('strong',cost));
      return row;
    }));
    render(active);
  }
  function compare(){
    const {pass,fail,from,to}=result;
    const start=name(from),end=name(to);
    $('#exchange').textContent=t('没问到的 '+start+' 和 '+end+' 能对换一夜。把一夜本国住宿从 '+start+' 挪到 '+end+'，再换回一夜境外住宿。所有合计和回信都没变。',
      'You skipped '+start+' and '+end+'. Move one home night from '+start+' to '+end+' and one night from abroad back. Every total and every reply stays the same.');
    const table=add('table','');
    table.createCaption().textContent=t('两份完整分配 · 每格为本国 / 境外','Two complete allocations · home / abroad in each cell');
    const headings=[t('列','Col.'),t('合计','Total'),t('达标','Pass'),t('未达标','Fail'),t('记录','Log')];
    const h=table.createTHead().insertRow();
    for(const title of headings){
      const th=add('th',title);th.scope='col';h.append(th);
    }
    function entry(section,key,values,cls=''){
      const tr=section.insertRow();tr.className=cls;
      const label=add('th',key);label.scope='row';tr.append(label);
      for(const text of values)tr.insertCell().textContent=text;
    }
    const body=table.createTBody();
    game.totals.forEach((total,i)=>{
      const swap=i===from||i===to,first='FG'.includes(name(i)),asked=first||list.includes(name(i));
      const tag=swap?t('对换','Swap'):asked?t(first?'第一封':'第二封',first?'1st':'2nd'):'–';
      entry(body,name(i),[total,pairAt(pass,i).join(' / '),pairAt(fail,i).join(' / '),tag],
        swap?'flipped':asked?'known':'');
    });
    const footer=table.createTFoot();
    entry(footer,t('四峰','Top 4'),['–',pass.peaks.join(' / '),fail.peaks.join(' / '),'']);
    entry(footer,t('门槛','Goal'),['≥','19 / 20','19 / 20','']);
    $('#statement').replaceChildren(table);
    const which=fail.peaks[0]<19?t('本国组','home'):t('境外组','abroad');
    const i=fail.peaks[0]<19?0:1;
    const plan=game.follow(0,0);
    const reveal=[start,end].filter(k=>plan.includes(k)).join(t(' 和 ',' and '));
    $('#split').textContent=t('对换后，'+which+'最忙四列从 '+pass.peaks[i]+' 夜降到 '+fail.peaks[i]+' 夜。改问 A、B 和 H 到 M，光看 '+reveal+' 就能分清这两份账。两封共用十枚。',
      'The top four for guests from '+which+' drop from '+pass.peaks[i]+' to '+fail.peaks[i]+' nights. Ask A, B and H through M instead. '+reveal+' would distinguish these two ledgers. That plan costs ten stamps in all.');
  }
  function render(active=true){
    result=posted?game.pair(list):null;
    const left=7-list.length;
    $('#remaining').textContent=posted?t('共用 '+(9-left)+' 枚',(9-left)+' stamps used'):
      t('还剩 '+left+' 枚',left+(left===1?' stamp left':' stamps left'));
    buttons.forEach((b,i)=>{
      const k=name(i),first='FG'.includes(k),wanted=list.includes(k),known=first||posted&&wanted;
      const count=game.totals[i];
      const answer=known?(first?'0 / 3':pairAt(result.pass,i).join(' / ')):wanted?'✓':'?';
      b.children[1].textContent=count;
      b.lastChild.textContent=answer;
      b.disabled=posted||first||!left&&!wanted;
      b.dataset.state=known?'revealed':wanted?'chosen':'free';
      b.setAttribute('aria-pressed',first||wanted);
      b.setAttribute('aria-label',k+t(' 合计 ',' total ')+count+(known?
        t(first?' 第一封 本国 / 境外 ':' 第二封 本国 / 境外 ',first?' first letter, home / abroad ':' second letter, home / abroad ')+answer:''));
    });
    $('#compose').hidden=posted;
    $('#clear-letter').disabled=!list;
    $('#sample-letter').textContent=left?t('帮我挑七列','Pick seven for me'):t('换一组','Try a different set');
    $('#receipt').hidden=!posted;
    if(posted)compare();
    const keep=active||posted||list||units!==1;
    link=mailState('thirteen',{units:keep?units:null,letter:keep?list:null,sent:posted?1:null},active);
    $('#repeat-letter').href=link.href;
  }
  $('#post-letter').onclick=()=>{posted=true;render();read($('#same'))};
  $('#rewrite').onclick=()=>{posted=false;render();read(buttons.find(b=>!b.disabled))};
  $('#clear-letter').onclick=()=>{list='';render();buttons[0].focus()};
  $('#sample-letter').onclick=()=>{
    const pool=game.free+game.free;
    let next;
    do{
      next=[...pool.slice(offset,offset+7)].sort().join('');
      offset=(offset+3)%game.free.length;
    }while(next===list);
    list=next;
    render();$('#post-letter').focus({preventScroll:true});
  };
  $('#download-pair').onclick=()=>{
    if(!result)return;
    const {pass,fail,from,to}=result;
    const replies=letters=>Object.fromEntries([...letters].map(k=>[k,pairAt(pass,game.letters.indexOf(k))]));
    const data={
      status:'Synthetic teaching example',unit_columns:units,
      model:{order:game.letters,rows:['home','abroad'],totals:game.totals,row_totals:[19,game.secondTotal],
        rank:4,thresholds:[19,20],comparison:'>='},
      first:replies('FG'),second:replies(list),stamps_used:2+list.length,
      home_transfer:[name(from),name(to)],ledgers:[pass,fail],
      sufficient_followup_for_first_answers:[...game.follow(0,0)],
      replay:'https://velvet8418.github.io/what-follows/six.html'+link.search+link.hash
    };
    const a=add('a','');
    a.href=URL.createObjectURL(new Blob([JSON.stringify(data,null,2)+'\n'],{type:'application/json'}));
    a.download='thirteen-'+units+'-'+(list||'blank')+'.json';
    document.body.append(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(a.href),20000);
  };
  showBook(false);
  $('#dispatch').hidden=false;
})();
