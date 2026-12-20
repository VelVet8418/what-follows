'use strict';
let mode=0,word='ABCABC';
const who=n=>'ABC'[n-1];
const turns=$('#turns');
for(let j=0;j<6;j++){
  const btn=document.createElement('button');
  btn.onclick=()=>{
    const newChar=who('ABC'.indexOf(word[j])===2?1:'ABC'.indexOf(word[j])+2);
    word=word.slice(0,j)+newChar+word.slice(j+1);paintDraft();
  };
  turns.append(btn);
}
function setWord(v){word=v;paintDraft()}
function paintDraft(){
  const data=DRAFTS[mode],fail=data.words[word];
  $$('#turns button').forEach((el,j)=>{
    const n=j+1, name=word[j];
    el.className='pass guest'+name;
    el.setAttribute('aria-label',t('第 '+n+' 次，'+name+'，点击换人','Turn '+n+', '+name+'. Select to change.'));
    el.replaceChildren(textNode('small',t('第 '+n+' 次','Turn '+n)),textNode('b',name));
  });
  $$('[data-word]').forEach(el=>el.setAttribute('aria-pressed',word===el.dataset.word));
  const panel=$('#outcome');panel.replaceChildren();
  panel.className=fail?'fails':'passes';
  if(!fail){
    panel.append(textNode('h3',t('这个顺序能保证 EFX。','EFX holds for every ranking.')));
    const list=document.createElement('ul');
    data.rows.forEach((v,j)=>{
      const positions=Array.from(word).flatMap((x,i)=>x===who(j+1)?[i]:[]);
      const [a,b]=positions;
      list.append(textNode('li',who(j+1)+'　'+t('第 '+(a+1)+'、'+(b+1)+' 次，至少 ','Turns '+(a+1)+' and '+(b+1)+', at least ')+v[a]+' + '+v[b]+' = '+(v[a]+v[b])+t(' 分。',' points.')));
    });
    panel.append(list,textNode('p',t('三个保证值都不低于各自第一名的分数。别人的两张票拿掉任意一张，剩下的一张都不会更好。','Each guaranteed sum meets that guest’s top score. Removing one ticket from any other pair leaves at most one top-scoring ticket.')));
  }else{
    const [i,j,rank,removed,own,kept]=fail;
    const a=who(i),b=who(j);
    panel.append(textNode('h3',t('有反例。站在 '+a+' 的位置看。','A counterexample from '+a+'’s seat.')),
      textNode('p',t('给票按取走次序编号。'+a+' 的喜好从高到低是 '+rank.join('、')+'，其余两人都偏好编号小的票。','Number tickets in the order taken. '+a+' prefers '+rank.join(' › ')+'. Everyone else prefers lower numbers.')));
    const taken=x=>Array.from(word).flatMap((y,k)=>y===x?[k+1]:[]);
    const scores=ids=>ids.length?ids.map(k=>data.rows[i-1][rank.indexOf(k)]).join(' + '):'0';
    const keptIds=taken(b).filter(g=>g!==removed);
    const f=textNode('div','','mathline');
    f.append(textNode('span',a+'　'+scores(taken(a))+' = '+own),textNode('strong','<'),textNode('span',b+'　'+scores(keptIds)+' = '+kept));
    panel.append(f,textNode('p',t('按 '+a+' 的计分，自己的票共 '+own+' 分。拿掉 '+b+' 的 '+removed+' 号票，剩下的仍值 '+kept+' 分。','On '+a+'’s scale their own bundle is worth '+own+'. Remove ticket '+removed+' from '+b+'’s bundle. The rest is still worth '+kept+'.')));
  }
}
function setMode(m){
  mode=m;
  const d=DRAFTS[m],passes=Object.keys(d.words).filter(w=>!d.words[w]);
  $('#personas').replaceChildren(...d.rows.map((row,i)=>{
    const z=textNode('div','');z.append(textNode('b',who(i+1),'guest'+who(i+1)),textNode('span',row.join('   ')));return z;
  }));
  $('#wordtitle').textContent=t('729 种顺序里，'+passes.length+' 种通过。展开试选。',passes.length+' of 729 orders pass. Try them here.');
  $('#words-list').replaceChildren(...passes.map(w=>{
    const btn=textNode('button',w);btn.dataset.word=w;btn.onclick=()=>setWord(w);return btn;
  }));
  $$('[data-mode]').forEach(b=>b.setAttribute('aria-pressed',Number(b.dataset.mode)===mode));
  paintDraft();
}
$$('.presets [data-word]').forEach(b=>b.onclick=()=>setWord(b.dataset.word));
$$('[data-mode]').forEach(b=>b.onclick=()=>setMode(Number(b.dataset.mode)));
$('#random').onclick=()=>setWord(Array.from({length:6},()=>who(1+Math.floor(Math.random()*3))).join(''));
setMode(0);
