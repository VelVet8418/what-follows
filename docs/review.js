'use strict';
(() => {
  const {schema,snapshot,tracks}=window.TITLES;
  const topics={
    tourism:[t('旅游','Tourism'),t('关注旅游季节性、游客流量、拥挤与疏导。','Look for tourism seasonality, visitor flows, crowding and dispersal.')],
    fairness:[t('公平分配','Fair division'),t('关注物品、资源或任务分给不同人时的公平。','Look for fairness when dividing goods, resources or tasks among people.')],
    disclosure:[t('财务披露','Reporting'),t('关注企业按分部、产品或地区拆分的财务报告与披露。','Look for financial reporting by segment, product or geography, or disaggregated financial disclosures.')],
    method:[t('研究方法','Methods'),t('关注从汇总到个体的推断、辛普森悖论、部分识别与因果可迁移性。','Look for inference from groups to individuals, Simpson’s paradox, partial identification or causal transportability.')]
  };
  const names={direct:t('直接相关','Direct match'),unclear:t('不确定','Unclear'),mismatch:t('疑似错配','Possible mismatch')};
  const own=(obj,k)=>Object.prototype.hasOwnProperty.call(obj,k);
  const cache=new Map();
  const key=track=>'wf-title-v1-'+snapshot.slice(0,12)+'-'+track;
  const pad=n=>String(n).padStart(2,'0');
  const finished=r=>Boolean(r.label && r.note.trim());
  const count=rv=>rv.rows.filter(finished).length;
  const full=rv=>count(rv)===rv.rows.length;
  const entry=$('#why');
  let data,pending,loading;
  const sameKeys=(obj,list)=>obj && typeof obj==='object' && !Array.isArray(obj) &&
    Object.keys(obj).length===list.split(' ').length && list.split(' ').every(k=>own(obj,k));
  function valid(r){
    if(!sameKeys(r,'current revealed rows schema snapshot track') ||
      r.schema!==schema || r.snapshot!==snapshot || typeof r.track!=='string' || !own(tracks,r.track) ||
      !Number.isInteger(r.current) || r.current<0 || r.current>=25 || typeof r.revealed!=='boolean' ||
      !Array.isArray(r.rows) || r.rows.length!==25) return false;
    const ok=r.rows.every((a,i)=>sameKeys(a,'id label note') && a.id===tracks[r.track][i].id &&
      typeof a.label==='string' && (!a.label || own(names,a.label)) &&
      typeof a.note==='string' && a.note.length<=480 && !/[\u0000-\u0008\u000b-\u001f\ud800-\udfff]/u.test(a.note));
    return ok && (!r.revealed || full(r));
  }
  function blank(track){
    return {schema,snapshot,track,revealed:false,current:0,rows:tracks[track].map(({id})=>({id,label:'',note:''}))};
  }
  function read(track){
    if(cache.has(track))return cache.get(track);
    try{
      const raw=JSON.parse(sessionStorage.getItem(key(track)));
      if(valid(raw) && raw.track===track)return raw;
    }catch{}
    return blank(track);
  }
  function keep(){
    cache.set(data.track,data);
    try{
      sessionStorage.setItem(key(data.track),JSON.stringify(data));
      $('#cache').textContent=t('已暂存于本标签页。','Saved in this tab for now.');
    }catch{
      $('#cache').textContent=t('浏览器未允许暂存。离开或切换语言前请保存文件。','Storage unavailable. Save a file before leaving or switching languages.');
    }
  }
  function download(name,obj){
    const link=document.createElement('a');
    link.href=URL.createObjectURL(new Blob([JSON.stringify(obj,null,2)+'\n'],{type:'application/json'}));
    link.download='What-Follows-'+name+'-'+obj.track+'.json';
    document.body.append(link);link.click();link.remove();
    setTimeout(()=>URL.revokeObjectURL(link.href),5000);
  }
  function progress(){
    const n=count(data);
    $('#done').textContent=n+' / 25 '+t('张已完成','complete');
    $('#empty').hidden=full(data);
    $('#reveal').hidden=!full(data)||data.revealed;
    $$('#indexing button').forEach((b,i)=>{
      const a=data.rows[i];
      b.classList.toggle('ready',finished(a));
      b.classList.toggle('changed',data.revealed && window.READINGS?.labels[a.id]?.label!==a.label);
      b.setAttribute('aria-current',String(data.current===i));
      b.setAttribute('aria-label',t('第 '+(i+1)+' 张','Card '+(i+1))+' · '+
        (finished(a)?t('已完成','complete'):t('未完成','unfinished')));
    });
  }
  function lines(){
    return data.rows.map((a,i)=>{
      const reading=window.READINGS.labels[a.id];
      return {rank:i+1, ...tracks[data.track][i],review:a.label,reason:a.note,
        project:reading.label,project_zh:reading.zh,project_en:reading.en,match:reading.match};
    });
  }
  function compare(){
    $('#result').hidden=false;
    const diff=lines().filter(x=>x.review!==x.project);
    $('#summary').textContent=t('有 '+diff.length+' 张，意见不同。',diff.length===1?'One reading differs.':diff.length+' readings differ.');
    const list=$('#different');
    list.replaceChildren();
    for(const row of diff){
      const b=textNode('button',pad(row.rank)+'　'+row.id);
      b.onclick=()=>turn(row.rank-1,true);
      list.append(b);
    }
    if(!diff.length) list.append(textNode('p',t('一致也可能是一起误读。你愿意查哪一篇？','Two readers can miss the same thing. Which source would you check?'),'fine'));
  }
  function after(row){
    const panel=$('#after');
    panel.hidden=!data.revealed;
    panel.replaceChildren();
    if(!data.revealed)return;
    if(!window.READINGS){panel.textContent=t('正在打开初判。','Loading the initial readings.');return}
    const note=window.READINGS.labels[row.id];
    panel.append(textNode('b',t('AI 初判　','AI reading　')+names[note.label]),
      textNode('p',t(note.zh,note.en)),
      textNode('p',t('索引首次匹配的文字　','First rule match　')+note.match));
    const a=textNode('a',t('查看题录 ↗','Open index record ↗'));
    a.href='library.html?search='+encodeURIComponent(row.id)+(en?'&lang=en':'')+'#index';
    a.target='_blank';a.rel='noopener';panel.append(a);
  }
  function turn(i,move=false){
    data.current=i;
    const title=tracks[data.track][i];
    const row=data.rows[i];
    $('#leaf').textContent=pad(i+1)+' / 25';
    $('#meta').textContent=title.type+' · '+title.id;
    $('#title').textContent=title.title;
    $('#back').disabled=i===0;
    $('#marks').disabled=entry.readOnly=data.revealed;
    for(const el of $$('#marks input')) el.checked=el.value===row.label;
    entry.value=row.note;
    $('#next').textContent=i<24?t('下一张 →','Next →'):data.revealed?t('查看分歧 ↓','Differences ↓'):
      full(data)?t('完成 ↓','Finish ↓'):t('继续补写 →','Keep going →');
    after(row);
    progress();
    keep();
    if(move){
      $('#title').focus({preventScroll:true});
      const box=$('#card').getBoundingClientRect();
      if(box.top<0 || box.bottom>innerHeight)$('#card').scrollIntoView({block:'start'});
    }
  }
  function change(){
    if(data.revealed)return;
    const row=data.rows[data.current];
    row.label=$('#marks input:checked')?.value||'';
    row.note=entry.value;
    if(data.current===24)$('#next').textContent=full(data)?t('完成 ↓','Finish ↓'):t('继续补写 →','Keep going →');
    progress();keep();
  }
  function loadKey(){
    if(loading)return loading;
    loading=new Promise((resolve,reject)=>{
      const script=document.createElement('script');
      script.src='assets/readings.js';
      script.onload=()=>{
        const key=window.READINGS;
        if(key?.snapshot===snapshot && key?.schema===schema && Object.values(tracks).flat().every(row=>key.labels[row.id]))resolve();
        else reject();
      };
      script.onerror=reject;
      document.head.append(script);
    });
    return loading;
  }
  async function reveal(scroll){
    const target=data;
    if(!full(target))return;
    $('#reveal').disabled=true;
    try{
      await loadKey();
      if(data!==target || !full(target))return;
      data.revealed=true;
      compare();turn(data.current);
      if(scroll){$('#summary').focus({preventScroll:true});$('#result').scrollIntoView()}
    }catch{
      loading=null;
      if(data===target){
        const msg=t('无法读取当前版本的 AI 初判。请导出进度，再重新打开此页。','Initial readings unavailable for this edition. Save progress, then reopen the page.');
        if(data.revealed)$('#after').textContent=msg;
        $('#message').textContent=msg;
      }
    }finally{$('#reveal').disabled=false}
  }
  function cancel(){
    pending=null;
    $('#confirm').hidden=true;
    $('#message').textContent='';
  }
  function ask(msg,fn){
    pending=fn;
    $('#replace').textContent=msg;
    $('#confirm').hidden=false;
    $('#cancel').focus();
  }
  function choose(rv,move=false){
    data=rv;cancel();
    $('#result').hidden=true;
    $('#scope').textContent=topics[rv.track][1];
    $$('#decks button').forEach(b=>b.setAttribute('aria-pressed',String(rv.track===b.dataset.topic)));
    const u=new URL(location.href);
    u.searchParams.set('topic',rv.track);
    try{history.replaceState(null,'',u.href)}catch{}
    turn(rv.current,move);
    if(data.revealed)reveal(false);
  }
  function nextBlank(){
    for(let step=1;step<=25;step++){
      const i=(data.current+step)%25;
      if(!finished(data.rows[i])){
        turn(i,true);
        if(data.rows[i].label)entry.focus();
        else $('#marks input').focus();
        break;
      }
    }
  }
  for(const track of Object.keys(topics)){
    const btn=textNode('button',topics[track][0]);
    btn.dataset.topic=track;
    btn.onclick=()=>choose(read(track));
    $('#decks').append(btn);
  }
  for(let i=0;i<25;i++){
    const b=textNode('button',pad(i+1));
    b.onclick=()=>turn(i,true);
    $('#indexing').append(b);
  }
  $('#marks').onchange=entry.oninput=change;
  $('#next').onclick=()=>{
    if(data.current<24)turn(data.current+1,true);
    else if(!full(data))nextBlank();
    else if(data.revealed)$('#summary').focus();
    else $('#reveal').focus();
  };
  $('#back').onclick=()=>turn(Math.max(0,data.current-1),true);
  $('#empty').onclick=nextBlank;
  $('#reveal').onclick=()=>reveal(true);
  $('#save').onclick=()=>download('title',data);
  $('#save-diff').onclick=()=>download('comparison',{schema:'what-follows/title-comparison/v1',snapshot,track:data.track,comparison:lines()});
  $('#reset').onclick=()=>ask(t('清空“'+topics[data.track][0]+'”的 25 张记录？需要保留的内容请先保存。','Clear all 25 cards in '+topics[data.track][0]+'? Save a file first to keep a copy.'),()=>choose(blank(data.track),true));
  $('#load').onclick=()=>{cancel();$('#file').click()};
  $('#file').onchange=async e=>{
    const file=e.target.files[0];
    e.target.value='';
    if(!file)return;
    try{
      if(file.size>131072)throw new Error();
      const rv=JSON.parse(new TextDecoder('utf-8',{fatal:true}).decode(await file.arrayBuffer()));
      if(!valid(rv))throw new Error();
      const name=topics[rv.track][0];
      ask(t('用文件替换“'+name+'”的本页记录？','Replace the '+name+' cards in this tab?')+
        ' '+count(rv)+' / 25 · '+(rv.revealed?t('已看过初判','already compared'):t('尚未对照','pending comparison')),()=>choose(rv,true));
    }catch{
      cancel();
      $('#message').textContent=t('没有改动。请选同一版本导出的进度文件，不要选对照表。','No changes. Choose a progress file from this edition. Comparison reports cannot be imported.');
    }
  };
  $('#yes').onclick=()=>{const action=pending;cancel();if(action)action()};
  $('#cancel').onclick=cancel;
  const selected=new URLSearchParams(location.search).get('topic');
  choose(read(own(topics,selected)?selected:'tourism'));
})();
