'use strict';
const photos=window.PHOTOS;
function anchor(label,url) {
  const node=textNode('a',label);node.href=url;node.rel='noopener';node.target='_blank';return node;
}
function credit(item,full=false){
  const c=textNode('div','','credit');
  const creator=item.author.includes('dihe.eu')?
     anchor(item.author.replace(' / CC BY-SA 4.0',''),'https://www.dihe.eu/'):document.createTextNode(item.author);
  if(item.author==='Dietmar Rabich'){
    c.append(anchor(item.author,'https://commons.wikimedia.org/wiki/User:XRay'),' / ',
      anchor('Wikimedia Commons','https://commons.wikimedia.org/'),' / ',anchor('“'+item.title+'”',item.url),
      ' / ',anchor(item.license,item.license_url));
  }else{
    c.append(creator,' · ',anchor(item.license,item.license_url),' · ',anchor(full?item.title:t('来源','Source'),item.url));
  }
  if(full)c.append(' · ',anchor(t('来源图片','Source image'),item.image_url));
  return c;
}
const bend=photos.find(r=>r.file==='saarschleife-autumn.webp');
$('#bend-credit').append(textNode('span',bend.place+' · '+bend.date),credit(bend));
['day','night'].forEach(v=>{
  const item=photos.find(o=>o.file==='city-markt-'+v+'.webp');
  const node=credit(item);node.prepend((v==='day'?t('日景','Day'):t('夜景','Night'))+'　');
  $('#two-credits').append(node);
});
const divider=$('#compare-range');
divider.oninput=()=>$('#compare').style.setProperty('--part',divider.value+'%');
$$('[data-pos]').forEach(b=>b.onclick=()=>{divider.value=b.dataset.pos;divider.oninput()});
let selection=photos.slice(),at=0;
const modal=$('#view');
function showPhoto(i){
  at=(i+selection.length)%selection.length;
  const pic=selection[at];
  $('#hero-photo').src='photos/'+pic.file;$('#hero-photo').alt=t(pic.zh,pic.en);
  $('#label').textContent=t(pic.zh,pic.en);
  $('#dateplace').textContent=pic.place+' · '+pic.date+' · '+pic.width+' × '+pic.height;
  $('#record').replaceChildren(credit(pic,true));
  $('#changes').textContent=t('等比转换为 WebP，未加滤镜。网页预览可能局部取景，完整画幅见上图。许可及处理细节见逐图清单。',pic.changes);
  if(pic.file==='city-berliner-promenade.webp')$('#changes').textContent+=t(' 公有领域指照片版权，画面中的商标仍受独立保护。',' Public-domain status concerns the photograph. Visible trademarks retain separate protection.');
  $('#count').textContent=(at+1)+' / '+selection.length;
  $('#full').href='photos/'+pic.file;
  if(!modal.open)modal.showModal();
  modal.scrollTop=0;
}
function drawGallery(cat){
  selection=photos.filter(item=>cat==='all'||item.category===cat);
  const gallery=$('#gallery');gallery.replaceChildren();
  selection.forEach((pic,i)=>{
    const fig=document.createElement('figure'),img=document.createElement('img'),b=document.createElement('button');
    img.loading='lazy';img.decoding='async';img.src='photos/'+pic.file;
    img.width=pic.width;img.height=pic.height;img.alt=t(pic.zh,pic.en);
    b.onclick=()=>showPhoto(i);b.append(img);
    const cap=document.createElement('figcaption');
    cap.append(textNode('span',pic.date+'　'+pic.place),textNode('p',t(pic.zh,pic.en)),credit(pic));
    fig.append(b,cap);gallery.append(fig);
  });
}
drawGallery('all');
$$('[data-cat]').forEach(btn=>btn.onclick=()=>{
  $$('[data-cat]').forEach(b=>b.setAttribute('aria-pressed',b===btn));
  drawGallery(btn.dataset.cat);
});
$('#close').onclick=()=>modal.close();
$$('[data-dir]').forEach(b=>b.onclick=()=>showPhoto(at+Number(b.dataset.dir)));
modal.addEventListener('keydown',e=>{
  if(e.key==='ArrowLeft')showPhoto(at-1);
  if(e.key==='ArrowRight')showPhoto(at+1);
});
modal.addEventListener('click',e=>{
  const r=modal.getBoundingClientRect();
  if(e.target===modal&&(e.clientX<r.left||e.clientX>r.right||e.clientY<r.top||e.clientY>r.bottom))modal.close();
});
let start;
modal.addEventListener('touchstart',e=>{start=e.touches[0]},{passive:true});
modal.addEventListener('touchend',e=>{
  if(!start)return;
  const dx=e.changedTouches[0].clientX-start.clientX,dy=e.changedTouches[0].clientY-start.clientY;
  if(Math.abs(dx)>64&&Math.abs(dx)>2*Math.abs(dy))showPhoto(at-Math.sign(dx));
  start=null;
},{passive:true});
