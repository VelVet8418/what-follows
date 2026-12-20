'use strict';
const {works,review,summary,warnings,sample}=window.LIBRARY;
const tracks={tourism:t('旅游','Tourism'),fairness:t('公平分配','Fair division'),disclosure:t('财务披露','Reporting'),method:t('方法','Methods')};
const lenses={
  aggregation:t('聚合','Aggregation'),limits:t('界限','Bounds'),change:t('变化','Change'),replication:t('复核','Replication'),
  proof:t('证明与计算','Proof & code'),fairness:t('公平','Fairness'),measurement:t('测量','Measures'),disclosure:t('披露','Disclosure')
};
const url=new URL(location.href);
function updateAddress() {
  try {history.replaceState(null,'',url.href)} catch {}
}
let current=0;
function readNote(r,focus=false) {
  current=review.indexOf(r);
  $('#cat').textContent=r.id+'　'+tracks[r.track]+' · '+r.year;
  $('#level').textContent=r.level==='full'?t('核对全文段落','Passage checked'):t('只读到摘要','Abstract only');
  $('#finding').textContent=r[t('zh','en')];
  $('#question').textContent=r[t('question_zh','question_en')];
  $('#source').textContent=r.title+' ↗';
  $('#source').href=r.url;
  $('#locator').textContent=r.locator;
  const u=new URL(location.href);
  u.search='';u.searchParams.set('note',r.id);if(en) u.searchParams.set('lang','en');u.hash='desk';
  $('#permalink').href=u.href;
  $$('[data-id]').forEach(b=>b.setAttribute('aria-pressed',r.id===b.dataset.id));
  if(focus) {
    url.searchParams.set('note',r.id);url.hash='desk';updateAddress();
    if(matchMedia('(max-width: 760px)').matches) $('#note').scrollIntoView({block:'nearest'});
  }
}
for(const [key,label] of Object.entries(tracks)){
  const block=document.createElement('div');
  block.append(textNode('span',label));
  for(const r of review.filter(item=>item.track===key)){
    const b=textNode('button',r.id);b.dataset.id=r.id;
    b.title=r.title;
    b.setAttribute('aria-label',r.id+' · '+r.title);
    b.onclick=()=>readNote(r,true);
    block.append(b);
  }
  $('#bookmarks').append(block);
}
readNote(review.find(r=>r.id===url.searchParams.get('note'))||review[2]);
$('#nextnote').onclick=()=>readNote(review[(current+1)%review.length],true);

const filterNames=['search','track','lens','since','access'];
const fields=Object.fromEntries(filterNames.map(k=>[k,$('#'+k)]));
function options(el,all,choices) {
  el.add(new Option(all,''));
  Object.entries(choices).forEach(([id,label])=>el.add(new Option(label,id)));
}
options(fields.track,t('全部方向','All tracks'),tracks);
options(fields.lens,t('全部线索','All keywords'),lenses);
options(fields.since,t('全部年份','All years'),{'y2024':'2024–2026','y2020':'2020–2026','y2010':'2010–2026',early:t('早于 2010','Before 2010')});
options(fields.access,t('不限','Any'),{yes:t('标记为开放','Flagged OA'),no:t('无开放标记','No OA flag')});
for(const [key,el] of Object.entries(fields)){
  const value=url.searchParams.get(key);
  if(value && (el.type==='search'||[...el.options].some(v=>v.value===value)))el.value=value;
}
const table=$('#counts');
const hr=table.createTHead().insertRow();
for(const label of [t('方向','Track'),t('全部','All'),...Object.values(lenses)]){
  const h=textNode('th',label);h.scope='col';hr.append(h);
}
const body=table.createTBody();
for(const [track,label] of Object.entries(tracks)){
  const tr=body.insertRow();
  const h=textNode('th',label);h.scope='row';tr.append(h);
  for(const lens of ['',...Object.keys(lenses)]){
    const n=lens?summary.lens_counts[track][lens]:summary.track_counts[track];
    const b=textNode('button',num(n));
    b.dataset.track=track;b.dataset.lens=lens;
    b.setAttribute('aria-label',label+' · '+(lenses[lens]||t('全部','All'))+' · '+num(n));
    b.style.setProperty('--shade',lens?Math.log10(1+n)/3.35:0);
    b.onclick=()=>{
      fields.track.value=track;fields.lens.value=lens;
      fields.since.value='';fields.access.value='';fields.search.value='';
      filter();$('#finder').scrollIntoView();fields.search.focus({preventScroll:true});
    };
    tr.insertCell().append(b);
  }
}
const list=$('#results');
const size=12;
let matches=[],page=1;
const normal=v=>v.normalize('NFKD').replace(/[\u0300-\u036f]/g,'').toLowerCase();
const prepared=works.map(w=>({w,text:normal([w.title,w.doi,w.id].join(' '))}))
 .sort((a,b)=>b.w.year-a.w.year||a.w.title.localeCompare(b.w.title,'en')||a.w.id.localeCompare(b.w.id));
function filter(keep=false) {
  const {track,lens,access,since,search}=Object.fromEntries(Object.entries(fields).map(([k,v])=>[k,v.value.trim()]));
  const bits=normal(search.replace(/https?:\/\/(?:dx\.)?(?:doi\.org|openalex\.org)\//ig,'')).split(/\s+/).filter(Boolean);
  matches=prepared.filter(({w,text})=>
      (!track||w.track.includes(track))&&(!lens||w.lens.includes(lens))&&
      (!access||w.oa===(access==='yes'))&&
      (!since||(since==='early'?w.year<2010:w.year>=Number(since.slice(1))))&&bits.every(b=>text.includes(b))
    ).map(a=>a.w);
  page=keep?Math.min(Math.ceil(matches.length/size)||1,Math.max(1,Math.floor(Number(url.searchParams.get('page'))||1))):1;
  $$('#counts button').forEach(btn=>btn.setAttribute('aria-pressed',btn.dataset.track===track&&btn.dataset.lens===lens));
  $('#count').textContent=t('匹配 '+num(matches.length)+' 条',num(matches.length)+(matches.length===1?' match':' matches'));
  $('#save').disabled=!matches.length;
  if(!keep)url.hash='index';
  drawPage();
}
function drawPage(scroll=false){
  list.replaceChildren();
  const offset=(page-1)*size;
  list.start=offset+1;
  for(const r of matches.slice(offset,offset+size)){
    const li=document.createElement('li');
    const desc=textNode('div','','meta');
    desc.append(textNode('span',String(r.year)),textNode('span',r.track.map(v=>tracks[v]).join(' · ')));
    if(r.oa)desc.append(textNode('span',t('开放标记','OA flag'),'teal'));
    const core=document.createElement('div');
    const a=textNode('a',r.title+' ↗','workname');a.dir='auto';
    const openalex='https://openalex.org/'+r.id;
    a.href=r.doi&&!warnings[r.id]?'https://doi.org/'+encodeURI(r.doi).replaceAll('#','%23').replaceAll('?','%3F'):openalex;
    const ids=textNode('div','','fine');
    const oa=textNode('a',r.id);oa.href=openalex;ids.append(oa);
    if(r.doi)ids.append(textNode('span',r.doi));
    core.append(a,ids);
    if(warnings[r.id])core.append(textNode('p',t('原记录已删除。开放标记不再能说明可以获取全文。',warnings[r.id]),'fine warn'));
    const mark=sample[r.id];
    if(mark && mark!=='direct'){
      const more=textNode('a',mark==='mismatch'?t('AI 初判 · 可能错配，查看理由','AI check · Possible mismatch. Review the reasons.'):t('AI 初判 · 主题不确定，查看理由','AI check · Ambiguous topic. Review the reasons.'),'fine warn');
      more.href=GH+'/blob/main/evidence/audit/decisions.csv';core.append(more);
    }
    li.append(desc,core);list.append(li);
  }
  if(!matches.length)list.append(textNode('li',t('当前筛选没有匹配。试试英文关键词，或清空筛选。','No matching titles. Try a different phrase or reset the filters.'),'empty'));
  $('#prev').disabled=page===1;$('#next').disabled=offset+size>=matches.length;
  $('#pager').hidden=matches.length<=size;
  $('#pageno').textContent=page+' / '+Math.max(1,Math.ceil(matches.length/size));
  for(const [key,el] of Object.entries(fields)){
    if(el.value)url.searchParams.set(key,el.value);else url.searchParams.delete(key);
  }
  if(page>1)url.searchParams.set('page',page);else url.searchParams.delete('page');
  if(scroll){url.hash='index';$('.resultsbar').scrollIntoView();$('.resultsbar').tabIndex=-1;$('.resultsbar').focus({preventScroll:true})}
  updateAddress();
}
$('#prev').onclick=()=>{page--;drawPage(true)};
$('#next').onclick=()=>{page++;drawPage(true)};
$('#finder').oninput=()=>filter();
$('#finder').onsubmit=e=>{e.preventDefault();filter()};
$('#finder').onreset=()=>setTimeout(()=>filter(),0);
$('#save').onclick=()=>{
  const data={source:'OpenAlex title metadata, CC0',snapshot:'2026-12-20',project:GH+'/tree/main/evidence',
    filters:Object.fromEntries(Object.entries(fields).map(([k,v])=>[k,v.value])),
    records:matches.map(r=>warnings[r.id]?{...r,warning:warnings[r.id]}:r)};
  const a=document.createElement('a');
  a.href=URL.createObjectURL(new Blob([JSON.stringify(data,null,2)],{type:'application/json'}));
  a.download='what-follows-'+matches.length+'.json';
  document.body.append(a);a.click();a.remove();
  setTimeout(()=>URL.revokeObjectURL(a.href),5000);
};
filter(true);
