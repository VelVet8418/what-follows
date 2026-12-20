/* The camera stays still. On request, dissolve to a new dated photograph. */
(()=>{
 'use strict';
 const geographical=[
   [t('德国','Germany'),$('#stage-title').textContent,$('#stage-note').textContent,$('#continue').textContent,'field'],
   [t('奥地利','Austria'),t('一年的开头，可以挪吗？','When does a year begin?'),
    t('山间小镇有雪季，也有暑假。把一年的起点从一月拨到七月，同一组住宿记录会不会讲出另一个故事？','A village in the Alps has a ski season and a summer holiday. Shift January to July. Will the same series of guest-nights tell a different story?'),
    t('转动蒂罗尔的日历 →','Turn the Tyrol calendar →'),'calendar'],
   [t('比利时','Belgium'),t('八月，只有一个。','Only one August.'),
    t('顺着乌尔特河，走进杜尔比。全省的旅客分成两组，两边都需要一个格外忙碌的八月。两组的需求，装得进同一个月吗？','Follow the Ourthe to Durbuy. For the province as a whole, two groups each need an unusually busy August. Can both fit into the same month?'),
    t('看看七月留下的线索 →','Open the July entry →'),'august'],
   [t('美国','United States'),t('窗亮了。门开了吗？','Lights on. Doors open?'),
    t('从湖岸望向芝加哥，再靠近一点。一张照片能不能证明酒店还在营业？两年的财报，又能告诉我们多少？','Look across the lake at Chicago. Come closer. Can a photograph prove a hotel was open? How much can two annual reports tell us?'),
    t('走近酒店的 540 扇窗 →','Read 540 windows →'),'hotel']
 ];
 const scenes=JOURNEY.flat(),n=scenes.length;
 const section=$('#fieldshot'),box=$('#slidebox'),image=$('.fieldframe img'),print=$('.neg img');
 const stops=$$('[data-stop]'),buttons=stops.map((_,i)=>JOURNEY.slice(0,i).flat().length);
 let index=0,last=-1,jump=0;
 function author(target,p){
   const name=textNode('a',p.author),lic=textNode('a',p.license);
   name.href=p.url;lic.href=p.license_url;
   for(const a of [name,lic]){a.target='_blank';a.rel='noopener'}
   target.replaceChildren(name,'　·　'+p.date+'　·　',lic);
 }
 function setFrame(node,p){
   node.alt=t(p.zh,p.en);node.src='photos/'+p.file;
 }
 function revealPrint(){
   const p=scenes[index];
   setFrame(print,p);
   $('#description').textContent=t(p.zh,p.en);
   $('#reel').textContent=$('#filmnumber').textContent;
   author($('#slidecredit'),p);
   $('#alter').textContent=t('网页画面转为 WebP。这里保留原构图。拍摄日期与地点取自来源记录。',p.changes+' Dates and places follow the source records.');
 }
 function project(move){
   const ticket=++jump,place=buttons.filter(i=>i<=index).length-1;
   const p=scenes[index];
   if(place!==last){
     const [country,title,note,link,slug]=geographical[place];
     $('#stage-line').textContent=t('实景手记　/　','FIELD NOTES　/　')+country.toUpperCase();
     $('#stage-title').textContent=title;$('#stage-note').textContent=note;
     $('#continue').textContent=link;$('#continue').href=slug+'.html'+(en?'?lang=en':'');
     stops.forEach((s,j)=>s.setAttribute('aria-pressed',place===j));
     last=place;
   }
   section.dataset.stop=place;
   $('#filmnumber').textContent=String(index+1).padStart(2,'0')+'　/　'+n;
   author($('#fieldcredit'),p);
   if(move){
     // Never leave another photographer's image under the current credit.
     image.style.opacity='0';setFrame(image,p);
     const done=()=>{if(ticket===jump)image.style.opacity='1'};
     if(image.decode)image.decode().then(done,done);
     else done();
   }else setFrame(image,p);
   if(box.open)revealPrint();
 }
 function step(dir){index=(index+dir+n)%n;project(true)}
 for(const [which,dir] of [['#laststill',-1],['#nextstill',1],['#lightback',-1],['#lightnext',1]]){
   $(which).onclick=()=>step(dir);
 }
 for(const [i,s] of stops.entries())s.onclick=()=>{index=buttons[i];project(true)};
 $('#openstill').onclick=()=>{
   revealPrint();box.showModal();
   document.documentElement.classList.add('cinema');
 };
 box.addEventListener('close',()=>document.documentElement.classList.remove('cinema'));
 section.addEventListener('keydown',e=>{
   if(!['ArrowLeft','ArrowRight'].includes(e.key)||e.altKey||e.metaKey||e.ctrlKey)return;
   e.preventDefault();
   const dir=e.key==='ArrowLeft'?-1:1;
   if(e.target.matches('[data-stop]')){
     const b=stops[(last+dir+stops.length)%stops.length];
     b.click();b.focus({preventScroll:true});
   }else step(dir);
 });
 for(const region of [section,$('.neg')]){
   let start=null;
   region.addEventListener('touchstart',e=>{
     if(e.target.closest('a,button')||(region===section&&box.open))return;
     start=e.touches.length===1?e.touches[0]:null;
   },{passive:true});
   region.addEventListener('touchend',e=>{
     if(!start||e.touches.length)return;
     const end=e.changedTouches[0],x=end.clientX-start.clientX,y=end.clientY-start.clientY;
     start=null;
     if(Math.abs(x)>Math.max(58,Math.abs(y)*1.6))step(x<0?1:-1);
   },{passive:true});
   region.addEventListener('touchcancel',()=>{start=null},{passive:true});
 }
 project(false);
})();
