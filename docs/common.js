'use strict';
const en = document.documentElement.lang === 'en';
const t = (zh, english) => en ? english : zh;
const $ = (q, el = document) => el.querySelector(q);
const $$ = (q, el = document) => [...el.querySelectorAll(q)];
const GH = 'https://github.com/VelVet8418/what-follows';
const num = n => n.toLocaleString('en-US');
const textNode = (tag, txt, cls = '') => {
  const e = document.createElement(tag);
  e.textContent = txt;
  if (cls) e.className = cls;
  return e;
};
function pref(key, val) { try { localStorage.setItem('wf-' + key, val) } catch {} }
function translate(root = document) {
  if (!en) return;
  $$('[data-en]',root).forEach(el => el.textContent = el.dataset.en);
  $$('[data-en-label]',root).forEach(el => el.setAttribute('aria-label',el.dataset.enLabel));
  $$('[data-en-place]',root).forEach(el => el.placeholder = el.dataset.enPlace);
  $$('[data-en-alt]',root).forEach(el => el.alt = el.dataset.enAlt);
  $$('a[href]',root).forEach(a=>{
    const link = a.getAttribute('href');
    if (/^[A-Za-z-]+\.html(?:[?#]|$)/.test(link)) {
      const url=new URL(link,location.href);
      url.searchParams.set('lang','en');a.href=url.href;
    }
  });
}
const brand = '<a class="brand" href="index.html"><svg viewBox="0 0 54 45" width="44" height="43" fill="none" aria-hidden="true"><path fill="currentColor" d="M11 21a16 16 0 1 1 32 0c-12 8-21-7-32 0Z"/><path d="M3 28Q14 21 26 27T50 26M9 34C19 30 32 41 44 33M17 41Q27 45 37 41" stroke="currentColor" stroke-width="2.4" stroke-linecap="round"/></svg><span>What Follows<span class="gold">?</span></span></a>';
const head = $('#masthead');
const home = !!$('#ride');
if (head) {
  head.innerHTML = brand + '<nav id="nav" aria-label="'+t('主菜单','Navigation')+'">' +
    [[home?'#lab':'index.html#lab',t('研究','Studies')],['field.html',t('实景','Field notes')],['library.html',t('文献','Library')],['community.html',t('共建','Join')]]
    .map(([a,b])=>'<a href="'+a+'">'+b+'</a>').join('')+
    '</nav><div class="utilities">'+
    (home?'<button id="sound" aria-pressed="false" aria-label="'+t('开启列车环境声','Play the train ambience')+'"><svg width="25" height="23" viewBox="0 0 26 24" aria-hidden="true"><path d="M2 10v5m5-10v14m5-17v20m5-16v12m5-9v6" stroke="currentColor" stroke-width="1.8" stroke-linecap="round"/><path class="mute" d="M1 1l23 22" stroke="currentColor" stroke-width="1.9" /></svg></button>':'')+
    '<button id="lang" aria-label="'+t('Read in English','切换为中文')+'">'+t('EN','中文')+'</button>'+
    '<button id="menu" aria-expanded="false" aria-controls="nav" aria-label="'+t('菜单','Menu')+'"><i></i><i></i></button></div>';
  $('#lang').onclick = () => {
    const l = t('en','zh');
    pref('lang',l);
    const u = new URL(location.href);
    if ($('#lang').dataset.search) u.search = $('#lang').dataset.search;
    u.searchParams.set('lang',l);
    location.href = u;
  };
  function toggleNav(open) {
    head.classList.toggle('open',open);
    $('#menu').setAttribute('aria-expanded',open);
  }
  $('#menu').onclick = ()=>toggleNav(!head.classList.contains('open'));
  head.addEventListener('click', e=> { if (e.target.closest('a')) toggleNav(false) });
  document.addEventListener('click', e=> { if (!head.contains(e.target)) toggleNav(false) });
  document.addEventListener('keydown', e=> { if(e.key==='Escape' && head.classList.contains('open')) {toggleNav(false);$('#menu').focus()} });
}
const foot = $('#credits');
if (foot) foot.innerHTML = '<div>'+brand+'<p>'+t('管理科学开放证明计划','An open management science project')+'</p></div>'+
  '<div class="links"><a href="index.html#lab">'+t('研究目录','Studies')+'</a><a href="library.html">'+t('文献索引','Library')+'</a><a href="community.html">'+t('参与项目','Contribute')+'</a><a href="'+GH+'">GitHub ↗</a><a href="'+GH+'/discussions">'+t('讨论区','Discussions')+' ↗</a></div>'+
  '<p class="fine">'+t('2026 年 12 月 · 人工智能辅助的开放研究，欢迎独立复核。','December 2026 · AI-assisted research, open for independent review.')+' <a href="'+GH+'/blob/main/NOTICE.md">'+t('许可与署名','Licences & credits')+'</a></p>';
translate();
$$('.copy').forEach(btn=>{
  btn.addEventListener('click',async()=>{
    const orig = btn.textContent;
    const str = $(btn.dataset.for).textContent.trim();
    try {await navigator.clipboard.writeText(str); btn.textContent=t('已复制','Copied')}
    catch { const range=document.createRange(); range.selectNodeContents($(btn.dataset.for));const s=getSelection();s.removeAllRanges();s.addRange(range);btn.textContent=t('已选中','Selected') }
    setTimeout(()=>btn.textContent=orig,1800);
  });
});
