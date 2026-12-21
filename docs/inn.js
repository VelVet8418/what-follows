'use strict';
(() => {
  const params = new URLSearchParams(location.search);
  const labels = t(['周五','周六','周日','周一'], ['Friday','Saturday','Sunday','Monday']);
  const slips = t(['甲','乙','丙'], ['A','B','C']);
  const included = [[0,1,2], [1,2,3], [0,2,3]];
  const pairs = [[0,1], [0,2], [1,2]];
  const start = [3, 1, 3, 3];
  let third = params.get('slips') === '3';
  let spare = third && params.get('sat') === '3';
  const limits = () => [4, spare ? 3 : 2, 3, 4];
  let row = start.slice();
  const saved = params.get('book') || '';
  if (/^[1-4]{4}$/.test(saved) && [...saved].every((x,i) => +x <= limits()[i])) {
    row = [...saved].map(Number);
  }
  const values = r => included.map(days => days.reduce((s, i) => s + r[i], 0));
  function enumerate() {
    const rows = limits().reduce((rows, max) => rows.flatMap(r =>
      Array.from({length:max}, (_,i) => [...r,i+1])), [[]]);
    const matches = which => rows.filter(r => which.every(i => values(r)[i] === 8));
    return {size:rows.length, pairs:pairs.map(matches), all:matches([0,1,2])};
  }
  let ledgers = enumerate();
  const book = $('.book');
  const active = $('#reply');
  const body = $('#slips tbody');
  const nights = labels.map((name, index) => {
    const node = textNode('div', '', 'night');
    const lights = textNode('div', '', 'lights');
    lights.setAttribute('aria-hidden','true');
    for (let i=0; i<4; ++i) lights.append(textNode('i','','window'));
    const label = textNode('strong',name);
    const total = textNode('span','','units');
    total.id = 'night-'+index;
    const controls = textNode('div','','change');
    for (const dir of [-1, 1]) {
      const button = textNode('button', dir < 0 ? '−' : '+');
      button.setAttribute('aria-label',t(name+(dir < 0 ? '少住一间' : '多住一间'),
        (dir < 0 ? 'Remove one room on ' : 'Add one room on ')+name));
      button.setAttribute('aria-describedby',total.id);
      button.onclick = () => {
        const next = row[index] + dir;
        if (next < 1 || next > limits()[index]) return;
        row[index] = next;
        const keep = document.activeElement === button;
        render();
        if (keep && button.disabled) $('button:enabled',controls).focus({preventScroll:true});
      };
      controls.append(button);
    }
    node.append(label, lights, total, controls);
    $('#nights').append(node);
    return {total,windows:$$('i',lights),buttons:$$('button',controls)};
  });
  function display(sum) {
    const count = third ? 3 : 2;
    body.replaceChildren();
    sum.slice(0,count).forEach((n,j) => {
      const tr = textNode('tr','','');
      const head = textNode('th',slips[j]);
      head.scope = 'row';
      tr.append(head);
      row.forEach((val,i) => {
        const present = included[j].includes(i);
        tr.append(textNode('td',present ? String(val) : '–',present ? '' : 'omit'));
      });
      tr.append(textNode('td',String(n)));
      tr.classList.toggle('met',n===8);
      body.append(tr);
    });
    const done = sum.slice(0,count).every(v=>v===8);
    active.dataset.met = String(done);
    if (done) {
      active.textContent = third ?
        t('三张都对上了。这是周六多开一间后唯一的解。','All three fit. This is the only joint ledger with the extra room.')
        : t('两张都对上了。吸墨纸下，露出了第三张报表的一角。','Both match. A corner of another slip peeks out from under the blotter.');
      return;
    }
    const misses = sum.slice(0,count).map((v,i) => {
      if (v === 8) return '';
      return t(slips[i]+'表'+(v<8?'少 ':'多 ')+Math.abs(v-8)+' 间夜',
        slips[i]+' is '+Math.abs(v-8)+(v<8?' short':' over'));
    }).filter(Boolean);
    active.textContent = misses.join(t('，',', '))+t('。','. ')+
      (third && misses.length === 1 && !spare ?
        t('试着换一对，看哪张会落单。','Try a different pair and watch the other slip.') : '');
  }
  let addressTimer;
  function writeLink() {
    const u = new URL(location.href);
    u.search = '';
    u.searchParams.set('lang',t('zh','en'));
    u.searchParams.set('book',row.join(''));
    if (third) u.searchParams.set('slips','3');
    if (spare) u.searchParams.set('sat','3');
    u.hash = 'desk';
    $('#share').href = u.href;
    // Keep both links current even when file URLs cannot be rewritten.
    $('#lang').dataset.search = u.search;
    clearTimeout(addressTimer);
    // A held key can otherwise exhaust the browser's history update limit.
    addressTimer = setTimeout(() => {
      const here = new URL(location.href);
      if (here.search === u.search) return;
      here.search = u.search;
      try { history.replaceState(null,'',here.href) } catch {}
    },400);
  }
  function render() {
    const caps = limits();
    nights.forEach(({total,windows,buttons},i) => {
      const x = row[i];
      total.replaceChildren(textNode('b',String(x)),' / '+caps[i]);
      total.setAttribute('aria-label',t('已住 '+x+' 间，上限 '+caps[i]+' 间',x+' occupied out of '+caps[i]));
      windows.forEach((w,j) => {
        w.classList.toggle('on',j<x);
        w.classList.toggle('closed',j>=caps[i]);
      });
      buttons[0].disabled = x<=1;
      buttons[1].disabled = x>=caps[i];
    });
    const sum = values(row);
    display(sum);
    $('#third-act').hidden = !third;
    $('#third').setAttribute('aria-expanded',String(third));
    $('#third').textContent = third ? t('收起丙表','Put C away') : t('展开第三张报表','Unfold the third slip');
    $('#example').hidden = third;
    $('#spare').checked = spare;
    $('#solution').hidden = !spare;
    $$('#pairs button').forEach((b,i) => b.setAttribute('aria-pressed',
      String(pairs[i].every(j => sum[j]===8) && sum.some(v=>v!==8))));
    const counts = ledgers.pairs.map(list=>list.length).join(' / ');
    $('#count').textContent = t(
      '按当前上限逐本试算 '+ledgers.size+' 本账。甲乙、甲丙、乙丙分别有 '+counts+' 种填法，三张共用有 '+ledgers.all.length+' 种。',
      'Testing all '+ledgers.size+' ledgers under the current limits gives '+counts+
      ' matches for AB, AC and BC respectively. All three fit '+ledgers.all.length+' ledger'+(ledgers.all.length===1?'':'s')+'.');
    writeLink();
  }
  function bringIntoView(el) {
    const rect = el.getBoundingClientRect();
    if (rect.top < 0 || rect.bottom > innerHeight) el.scrollIntoView({block:'nearest'});
  }
  function usePair(i) {
    const list = ledgers.pairs[i].filter(r=>!values(r).every(n=>n===8));
    const pos = list.findIndex(r=>r.every((n,j)=>n===row[j]));
    row = list[(pos+1)%list.length].slice();
    render();
    bringIntoView($('#slips'));
  }
  function setSpare(flag) {
    spare = flag;
    row[1] = Math.min(row[1],limits()[1]);
    ledgers = enumerate();
    render();
  }
  $('#third').onclick = () => {
    third = !third;
    $('#why').open = false;
    setSpare(false);
    if (third) bringIntoView($('#pairs'));
  };
  $('#reset').onclick = () => {
    row = start.slice();
    third = false;
    $('#why').open = false;
    setSpare(false);
    bringIntoView(book);
  };
  $('#example').onclick = () => usePair(0);
  $$('#pairs button').forEach((button,i) => button.onclick = () => usePair(i));
  $('#spare').onchange = event => setSpare(event.target.checked);
  $('#solution').onclick = () => {
    row = ledgers.all[0].slice();
    render();
    bringIntoView(book);
  };
  const cat = $('#cat');
  const message = $('#whiskers');
  function visit(open) {
    cat.setAttribute('aria-expanded',String(open));
    message.hidden = !open;
  }
  cat.onclick = () => visit(message.hidden);
  document.addEventListener('keydown',e => { if (e.key==='Escape') visit(false) });
  document.addEventListener('click',e => { if (!cat.contains(e.target)) visit(false) });
  const lane = $('#lane'), scene = $('#scene');
  if (!document.documentElement.classList.contains('still')) {
    let pending = false;
    function step() {
      pending = false;
      const y = Math.min(1,Math.max(0, -lane.getBoundingClientRect().top/lane.clientHeight));
      scene.style.transform = 'scale('+(1 + .36*y*y)+')';
      $('.arrival').style.opacity = String(Math.max(0,1 - y*1.65));
    }
    function schedule() {
      if (!pending) { pending = true; requestAnimationFrame(step) }
    }
    addEventListener('scroll',schedule,{passive:true});
    addEventListener('resize',schedule);
    step();
  }
  render();
})();
