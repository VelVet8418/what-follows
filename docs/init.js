// Set language and motion before the first paint, including file:// visits.
(() => {
  const attrs = document.documentElement;
  const query = new URLSearchParams(location.search);
  function read(k) { try { return localStorage.getItem('wf-' + k) } catch { return null } }
  const en = (query.get('lang') || read('lang') || 'zh') === 'en';
  attrs.lang = en ? 'en' : 'zh-CN';
  const reduce = read('motion') === 'off' || matchMedia('(prefers-reduced-motion: reduce)').matches;
  attrs.classList.toggle('still', reduce);
  attrs.classList.add('js');
})();
