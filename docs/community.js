'use strict';
const tasks=[
 {
 id:'T01',link:GH+'/issues/1',label:t('旅游与测量','Tourism measures'),tag:'tourism',
 title:t('换成跨年旺季，谁会消失？','What if peak season crosses New Year?'),
 brief:t('年内相邻两月的三例反转，和“任取两月”的五例没有重合。冬季目的地的一段旺季，可能被 12 月 31 日截断了。','None of the three reversals with consecutive months occur in the original five. A winter season can be split at 31 December.'),
 goal:t('找一个冬季目的地，按同一组完整数据重算自然年和 7 月至次年 6 月。列出月份、分母与结论，即使没有变化。','For one winter destination compare calendar years with July–June years on complete data. Report the months, denominators and any change, including none.'),
 links:['calendar.html','https://velvet8418.github.io/what-follows/calendar.html',GH+'/tree/main/tourism/calendar',GH+'/tree/main/tourism/sensitivity']
 },
 {
 id:'Q01',link:GH+'/issues/2',label:t('数学与形式化','Mathematics'),tag:'proof',
 title:t('先问哪个月，才不会白问？','Which question is worth asking first?'),
 brief:t('一个七个月的例子中，事先选好问题得问五次，先看答案再选只需三次。把两组扩到三组，每次仍看一整列。','In a seven-month example, a fixed list takes five questions. An adaptive plan needs three. Add a third group while keeping one whole column per question.'),
 goal:t('写出小规模整数穷举器，给出一组固定与自适应最少次数不同的三行表。附能重放的树和更短策略不可能的证据。','Write a small enumerator for three rows. Give an instance with different fixed and adaptive costs, a replayable tree and evidence ruling out shorter plans.'),
 links:['questions.html',GH+'/tree/main/tourism/adaptivity','https://velvet8418.github.io/what-follows/august.html#ten','https://velvet8418.github.io/what-follows/six.html',GH+'/tree/main/tourism/portfolio']
 },
 {
 id:'F01',link:GH+'/issues/3',label:t('公平分配','Fair division'),tag:'fairness',
 title:t('允许两张票并列第一呢？','What if two tickets tie for first?'),
 brief:t('六张票实验给每个人严格的名次。想象游客对两条游船线路完全无差别。由同一人或不同的人打破平局，哪些顺序仍然可靠？','Our six-ticket experiment uses strict rankings. A guest may be indifferent between two cruises. Which orders survive when the tie can be broken either way?'),
 goal:t('先写清分值和破同分规则。小规模枚举全部偏好，带来一个失效例子，或一段解释结果为何不变的证明。','Specify scores and tie-breaking. Enumerate a small domain and share a witness or an argument that the result is unchanged.'),
 links:['fairness.html',GH+'/tree/main/fairness']
 },
 {
 id:'D01',link:GH+'/issues/4',label:t('财务披露','Reporting'),tag:'disclosure',
 title:t('别的公司也有这句话吗？','Can you find that sentence elsewhere?'),
 brief:t('苹果年报里，管理层的一句话给出了交叉销售额的方向。换一家也同时公布产品和区域合计的公司，看一看文字又多告诉我们什么。','In Apple’s report one sentence settled the direction of a cross-classified sale. Find another issuer reporting totals by both product and region. What does its text add?'),
 goal:t('给出两年原文链接、页码、单位、两套一致的总数。写明数字能推出什么，文字又增加了什么。','Link two years, pages, units and reconciled totals. Separate what the numbers imply from what the narrative adds.'),
 links:['disclosure.html',GH+'/tree/main/disclosure','https://velvet8418.github.io/what-follows/hotel.html',GH+'/tree/main/disclosure/hotel']
 },
 {
 id:'L01',link:GH+'/issues/5',label:t('文献复核','Literature'),tag:'evidence',
 title:t('一个词，牵错了哪篇论文？','Which title slipped through?'),
 brief:t('题名里出现了一个熟悉的词。它说的真是我们研究的事吗？你会先读到一叠没有标记的题名卡。','A familiar word can mean something different in another field. You will start with a stack of unmarked title cards.'),
 goal:t('从固定样本挑一个方向。先独立判断 25 条题名，再对照初判。用具体编号指出分歧和可能的漏收。','Choose a track and judge its 25 sampled titles before reading our labels. Cite specific IDs, disagreements and likely omissions.'),
 links:['review.html','https://velvet8418.github.io/what-follows/review.html',GH+'/tree/main/evidence/audit']
 }
];
const addr=new URL(location.href);
let current;
function taskUrl(job){return job.link||GH+'/issues?q='+encodeURIComponent('is:issue label:'+job.tag)}
function pick(job,update=false){
  current=job;
  const k=tasks.indexOf(job);
  $('#code').textContent='№ '+job.id;
  $('#route').textContent=job.label;
  $('#job').textContent=job.title;
  $('#brief').textContent=job.brief;
  $('#target').textContent=job.goal;
  $('#work').href=taskUrl(job);
  $('#materials').textContent=job.id==='L01'?t('开始盲核 25 条','Review 25 titles'):t('打开材料','Open the materials');
  const demo=new URL(job.links[0],location.href);if(en)demo.searchParams.set('lang','en');$('#materials').href=demo.href;
  $$('[data-ticket]').forEach((b,i)=>b.setAttribute('aria-pressed',i===k));
  addr.searchParams.set('task',job.id);addr.hash='choose';
  if(update){try{history.replaceState(null,'',addr.href)}catch{}}
  $('#share-pass').href=addr.href;
}
for(const [i,job] of tasks.entries()){
  const b=document.createElement('button');b.dataset.ticket=job.id;
  b.append(textNode('span','0'+(i+1)),textNode('span',job.label),textNode('b','↗'));
  b.onclick=()=>pick(job,true);$('#stops').append(b);
}
pick(tasks.find(r=>r.id===addr.searchParams.get('task'))||tasks[0]);
$('#save-pass').onclick=()=>{
  const r=current;
  const data=['# What Follows? · '+r.id+' · '+r.label,'## '+r.title,r.brief,r.goal,...r.links.slice(1),taskUrl(r),t('请附可公开的来源、步骤和限制。','Include shareable sources, steps and limitations.')].join('\n\n')+'\n';
  const a=document.createElement('a');a.href=URL.createObjectURL(new Blob([data],{type:'text/markdown;charset=utf-8'}));
  a.download='What-Follows-'+r.id+'.md';document.body.append(a);a.click();a.remove();
  setTimeout(()=>URL.revokeObjectURL(a.href),5000);
};
const memo=$('#memo');
memo.value=t('我想核对的原话或结论\n\n出处、版本和位置\n\n我试过的步骤与结果\n\n还不能确定的部分','Claim I want to check\n\nSource, version and location\n\nSteps and results\n\nWhat remains uncertain');
$('#copymemo').onclick=async()=>{
  try{await navigator.clipboard.writeText(memo.value);$('#status').textContent=t('已复制，未发布。','Copied. Nothing has been posted.')}
  catch{memo.focus();memo.select();$('#status').textContent=t('已选中草稿，请复制。','Draft selected. Use Copy.')}
};
memo.oninput=()=>$('#status').textContent='';
