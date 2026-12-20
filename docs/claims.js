'use strict';
(()=>{
 const {claims,references}=window.LIBRARY;
 const entries=new Map([...review,...references].map(r=>[r.id,r]));
 const kind={empirical:t('公开数据','Published counts'),synthetic:t('假设情境','Hypothetical'),theory:t('理论命题','Formal model')};
 const grade={lean:t('含 Lean 核验','Includes Lean'),argument:t('数学推导','Written argument'),reproduction:t('数据复算','Recalculation')};
 const parts={known:t('前人说到哪里','In the cited source'),claim:t('我们核验的命题','What we checked'),scope:t('成立范围','Where it holds'),falsifier:t('怎样推翻这句话','What would refute it'),next:t('下一步可以试什么','A test to try next')};
 const start={T1:'atlas.html',T2:'assets/aggregate-peaks.pdf',T3:'windows.html',Q1:'windows.html?mask=4030#desk',Q2:'questions.html',Q3:'questions.html#batches',F1:'fairness.html',F2:'fairness.html',F3:'fairness.html#bonus',D1:'disclosure.html',D2:'disclosure.html',D3:'disclosure.html'};
 function anchor(label,href){
   const a=textNode('a',label);a.href=href;return a;
 }
 function here(path){
   const v=new URL(path,location.href);
   if(en&&v.pathname.endsWith('.html'))v.searchParams.set('lang','en');
   return v.href;
 }
 function display(r,focus=false){
   const row=r[t('zh','en')];
   const cited=r.sources.map(s=>entries.get(s));
   $('#tag').textContent=r.id+'　'+tracks[r.track]+' · '+kind[r.kind];
   $('#grade').textContent=grade[r.level];
   $('#claimtitle').textContent=row.title;
   $('#argument').replaceChildren(...Object.entries(parts).map(([k,title])=>{
      const p=textNode('p','');p.append(textNode('b',title),row[k]);return p;
   }));
   $('#citations').replaceChildren(...cited.map(z=>{
     const p=textNode('p','');
     const depth=z.level==='abstract'?t('仅摘要','Abstract only'):z.level==='full'?t('已核对相应段落','Passage checked'):t('补充引文','Additional source');
     p.append(anchor(z.id+'　'+z.title+' ↗',z.url));
     p.append(textNode('span',z.year+' · '+depth+' · '+z.locator));
     if(z.level!=='passage'){
       const link=anchor(t('打开这份笔记 ↑','Open note ↑'),here('library.html?note='+z.id+'&claim='+r.id+'#desk'));
       link.onclick=e=>{if(e.ctrlKey||e.metaKey||e.shiftKey||e.altKey)return;e.preventDefault();readNote(z,true);$('#desk').scrollIntoView()};
       p.append(link);
     }
     return p;
   }));
   $('#claimfiles').replaceChildren(...r.paths.map(p=>anchor(p+' ↗',GH+'/blob/main/'+p)));
   const jump=anchor(start[r.id].endsWith('.pdf')?t('读工作稿 PDF','Read the paper'):t('打开实验 →','Try it →'),here(start[r.id]));
   jump.className='ghostbtn';
   const idlink=anchor(t('本条链接','Link to this claim'),here('library.html?claim='+r.id+'#claims'));
   const help=r.issue?anchor(t('相关任务 #','Related task #')+r.issue,GH+'/issues/'+r.issue):
      anchor(t('到讨论区 ↗','Discuss ↗'),GH+'/discussions/'+(r.id==='Q3'?'7':'6'));
   $('#replyto').replaceChildren(jump,help,idlink);
   $('#saveclaim').onclick=()=>{
     const value={project:GH,claim:r,sources:cited,scope:GH+'/tree/main/evidence/claims'};
     const a=anchor('',URL.createObjectURL(new Blob([JSON.stringify(value,null,2)+'\n'],{type:'application/json'})));
     a.download='What-Follows-'+r.id+'.json';document.body.append(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(a.href),5000);
   };
   $$('[data-claim]').forEach(b=>b.setAttribute('aria-pressed',r.id===b.dataset.claim));
   if(focus){
     url.searchParams.set('claim',r.id);url.hash='claims';updateAddress();
     if(matchMedia('(max-width: 850px)').matches){
       $('#claimbody').scrollIntoView();$('#claimtitle').focus({preventScroll:true});
     }
   }
 }
 for(const r of claims){
    const b=textNode('button','');b.dataset.claim=r.id;
    b.append(textNode('small',r.id),textNode('span',r[t('zh','en')].title));b.onclick=()=>display(r,true);
    $('#claimlist').append(b);
 }
 display(claims.find(r=>r.id===url.searchParams.get('claim'))||claims[0]);
})();
