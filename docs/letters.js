(() => {
  'use strict';
  const desk = document.getElementById('post-office');
  if (!desk) return;
  const get = name => desk.querySelector('#post-' + name);
  const t = (zh, en) => document.documentElement.lang === 'en' ? en : zh;
  const node = (tag, text) => {
    const item = document.createElement(tag);
    item.textContent = text;
    return item;
  };
  const examples = {
    five:  { totals:[4,3,3,2,1],     home:5, rank:2, target:[5,6] },
    seven: { totals:[4,3,3,2,2,1,1], home:6, rank:2, target:[6,6] },
    three: { totals:[4,3,3,2,1],     home:4, rank:3, target:[4,8] },
    compact:{totals:[9,5,4,2,1],   home:10, rank:2, target:[10,8] }
  };
  const names = 'ABCDEFG';
  const sum = row => row.reduce((a,b) => a+b, 0);
  const peak = (row,k) => sum([...row].sort((a,b) => b-a).slice(0,k));
  const bit = i => 1 << i;
  const stamp = n => t(n+' 枚邮票', n+(n===1?' stamp':' stamps'));

  // The natural order of feasible rows is lexicographic in home counts.
  // The home count alone identifies a column because monthly totals are given.
  function partition(rows, cols) {
    const groups = new Map();
    for (const row of rows) {
      const key = cols.map(i => row.x[i]).join(',');
      if (!groups.has(key)) groups.set(key, []);
      groups.get(key).push(row);
    }
    return [...groups.values()];
  }

  function ledger({ totals, home, rank, target }) {
    const rows = [], months = totals.map((_,i) => i);
    function enumerate(x, left) {
      if (x.length < totals.length) {
        for (let v=0; v<=Math.min(left, totals[x.length]); v++) enumerate([...x,v], left-v);
      } else if (!left) {
        const y = x.map((v,i) => totals[i]-v);
        const pass = peak(x, rank)>=target[0] && peak(y, rank)>=target[1];
        rows.push({ x, y, pass });
      }
    }
    enumerate([], home);
    const cols = Array.from({length:bit(months.length)}, (_,mask) => months.filter(i => mask & bit(i)));
    const masks = cols.map((_,mask) => mask).sort((a,b) => cols[a].length-cols[b].length);
    // A fixed list must hit every set of differences between two opposite decisions.
    function shortest(group) {
      const no = group.filter(w => !w.pass);
      const differences = new Set();
      for (const a of group) if (a.pass) {
        for (const b of no) {
          let diff = 0;
          for (const i of months) if (a.x[i]!==b.x[i]) diff |= bit(i);
          differences.add(diff);
        }
      }
      const constraints = [...differences];
      return masks.find(mask => constraints.every(diff => mask & diff));
    }
    // No previously asked column can be present in a shortest follow-up:
    // such a column is constant in this group. Empty lists cost zero.
    const plans = cols.map(firstCols => {
      const replies = partition(rows, firstCols).map(group => {
        const next = shortest(group);
        return { group, next, need:cols[next].length };
      });
      replies.sort((a,b) => b.need-a.need || b.group.length-a.group.length);
      return { replies, cost:firstCols.length+replies[0].need };
    });
    const optimum = Math.min(...plans.map(plan => plan.cost));
    const best = masks.find(mask => mask && plans[mask].cost===optimum);
    return { rows, months, cols, plans, best, optimum, totals, home, rank, target };
  }

  let book, first, second, branch, last, selectedLast;
  const list = mask => book.cols[mask].map(i => names[i]).join(t('、',', '));
  const size = mask => book.cols[mask].length;
  function showReplyPicker(id, mask, replies, selected, which, change) {
    if (!mask) return;
    const label = node('label', which);
    const box = node('select','');
    box.id = 'post-' + id;
    replies.forEach((reply,i) => {
      const answer = book.cols[mask].map(j => names[j]+'='+reply.group[0].x[j]).join('  ');
      box.add(new Option(answer + (i===0 && size(mask)<5 ? t('（默认）',' (default)') : ''), String(i)));
    });
    box.value = String(selected);
    box.onchange = () => change(Number(box.value));
    label.append(box);
    get('choices').append(label);
  }

  function showGrid(seen, row, locked) {
    const grid = get('grid'), {totals,months} = book;
    grid.replaceChildren();
    grid.style.setProperty('--post-n', months.length);
    const header = node('div','');
    for (const title of [t('月份','Month'),t('合计','Total'),t('本国','Home'),t('境外','Abroad')]) {
      header.append(node('span',title));
    }
    grid.append(header);
    months.forEach(i => {
      const visible = !!(seen & bit(i));
      const col = node(visible || locked ? 'div' : 'label','');
      const title = t(names[i]+' 月共 '+totals[i]+' 夜','Month '+names[i]+', '+totals[i]+' nights total');
      col.append(node('span',names[i]), node('b',totals[i]));
      if (visible) {
        col.className = 'post-revealed';
        col.append(node('span',row.x[i]),node('span',row.y[i]));
        col.setAttribute('role','group');
        col.setAttribute('aria-label',title+t('，本国 '+row.x[i]+'，境外 '+row.y[i],
                                                ', home '+row.x[i]+', abroad '+row.y[i]));
      } else if (locked) {
        col.append(node('span','–'),node('span','–'));
      } else {
        const box = document.createElement('input');
        box.type = 'checkbox';
        box.value = names[i];
        box.setAttribute('aria-label',title);
        box.checked = !!((branch===null ? first : second) & bit(i));
        box.onchange = () => {
          if (branch===null) first ^= bit(i);
          else second ^= bit(i);
          describe();
        };
        col.append(box);
      }
      grid.append(col);
    });
  }

  function describe() {
    const plan = book.plans[first], one = size(first), two = size(second);
    const kind = branch===null ? t('第一封','First letter') : t('两封合计','Combined');
    get('fee').textContent = kind+'  '+(branch===null ? '' : one+' + '+two+' = ')+stamp(one+two);
    get('skip').hidden = branch!==null || !!first;
    get('send').disabled = !get('skip').hidden;
    get('send').textContent = last!==null ? t('重写第二封','Edit last letter') :
      branch===null ? t('寄出第一封','Send first letter') :
      (second ? t('寄出第二封','Send last letter') : t('不再追问','Stop here'));
    const n = plan.replies.length, worst = plan.replies[0].need;
    get('worst').textContent = t(
      '首封问 '+(list(first)||'零个月')+'，店主有 '+n+' 种回法。每次都选最短补问，最坏要花 ',
      'Opening with '+(list(first)||'an empty list')+' allows '+n+' possible '+(n===1?'reply':'replies')+
      '. With an optimal follow-up for each, the worst case costs ')+one+' + '+worst+' = '+stamp(plan.cost)+t('。','.');
    const yes = book.rows.filter(w => w.pass).length;
    get('best').textContent = t(
      book.rows.length+' 张可能的表中，有 '+yes+' 张达标。试遍 '+book.plans.length+' 种首封清单，最优的最坏费用为 '+stamp(book.optimum)+'，例如首封问 '+list(book.best)+'。一次列完所有问题则至少要 '+stamp(book.plans[0].cost)+'。',
      'Of '+book.rows.length+' possible tables, '+yes+' pass. Across all '+book.plans.length+
      ' first lists, the lowest worst-case cost is '+stamp(book.optimum)+'. Try starting with '+
      list(book.best)+'. A single fixed list needs at least '+stamp(book.plans[0].cost)+'.');
  }

  function evidence(row, seen) {
    const table = node('table','');
    table.append(node('caption',row.pass?t('是，两组都达标','Yes, both qualify'):t('否，至少一组不够','No, at least one falls short')));
    const {months, rank} = book;
    const data = [[t('月份','Month'),...months.map(i => names[i]),t('最旺'+rank+'月','Top '+rank)],
                  [t('本国','Home'), ...row.x,peak(row.x,rank)],
                  [t('境外','Abroad'),...row.y,peak(row.y,rank)]];
    data.forEach((values,i) => {
      const tr = table.insertRow();
      values.forEach((value,j) => {
        const cell = node(!i || !j ? 'th':'td',value);
        if (!i || !j) cell.scope = !j?'row':'col';
        if (j && (seen & bit(j-1))) cell.className = 'post-same';
        tr.append(cell);
      });
    });
    return table;
  }

  function result(group, seen, reply) {
    const out = get('result'), proof = get('proof');
    out.replaceChildren();
    proof.replaceChildren();
    if (!reply) return;
    const yes = group.find(r => r.pass), no = group.find(r => !r.pass);
    const mixed = yes && no;
    const passed = group.filter(w => w.pass).length;
    const title = mixed ? (last===null ? t('还要追问。','You need another reply.') : t('仍有两种可能。','Both answers are possible.'))
                        : (yes ? t('可以确定，两组都达标。','Decided. Both groups qualify.') :
                                 t('可以确定，至少一组不够。','Decided. At least one group falls short.'));
    out.append(node('strong', title), node('span', t(
      '共有 '+group.length+' 张表符合回信，其中 '+passed+' 张达标，'+(group.length-passed)+' 张不达标。',
      group.length===1 ? 'Only one table fits these replies.' : 'Of the '+group.length+' tables that fit, '+passed+(passed===1?' passes.':' pass.'))));
    const total = book.plans[first].cost;
    out.append(node('p',t(
      '这封首信有 '+book.plans[first].replies.length+' 种回法。每种都用最短补问，最坏共花 '+stamp(total)+'。',
      'With the shortest follow-up for each possible first reply, the worst case costs '+stamp(total)+' in all.')));
    if (last===null) {
      if (reply.need) out.append(node('p',t(
        '眼前这封回信，至少还要补问 '+reply.need+' 个月才能保证判准。',
        'To guarantee a decision after this reply, ask about at least '+reply.need+(reply.need===1?' more month.':' more months.'))));
      return;
    }
    const sufficient = last.every(r => !r.need);
    const guarantee = !second ? t('现在收手，还不能判准。','Stopping here leaves the question open.') : sufficient ? t('这份补问清单能应付每一种第二封回信。','This last list works for every possible final reply.') :
      t('这份补问清单不能保证判准。默认的第二封回信会留下相反的结论。','This last list cannot guarantee a decision. The default final reply leaves both outcomes possible.');
    out.append(node('p', guarantee+t(' 首封这样回复后，最短补问可选 ',' For this first reply, a shortest follow-up is ')+list(reply.next)+t('。','.')));
    if (mixed) {
      out.append(node('p',seen ? t('金色是两封信问过的月份。两张表在这些月份完全相同，结论却相反。','Gold marks the months you asked about. Both tables agree there, yet their verdicts differ.') :
                              t('两张表的月合计和分组总数都相同，结论却相反。','Both tables have identical margins and opposite verdicts.')));
      proof.append(evidence(yes,seen),evidence(no,seen));
    }
  }

  function render(focus) {
    const plan = book.plans[first], reply = plan.replies[branch];
    const final = last===null ? null : last[selectedLast];
    const settled = reply && !reply.need;
    const locked = settled || !!final;
    const seen = (reply ? first : 0) | (final ? second : 0);
    const group = final ? final.group : reply ? reply.group : book.rows;
    get('mark').textContent = final || (reply && !settled) ? '2 / 2' : '1 / 2';
    get('step').textContent = settled ? t('第一封就够了。','One letter settles it.') :
      final ? (second ? t('最后一封回信','The last reply') : t('不再追问。','No more questions.')) : reply ? t('只剩一封信了。','One letter left.') :
      t('第一封，先问哪几个月？','Which months go in your first letter?');
    get('instruction').textContent = !reply ? t('勾选月份，店主会一并写回两组夜数。默认回信会让你补问最多的月份。','Tick the months. Both groups’ counts arrive together. By default the innkeeper makes your next choice as hard as possible.') :
      settled ? t('不用再贴邮票。换个本国组的回答，看看结论会不会变。','Save the other stamps. Try another home count to see what changes.') :
      final ? t('店主已经合上账本。看看手里的线索够不够。','The ledger is closed. Do you have enough evidence?') :
      t('勾选要追问的月份。这次必须一次问完。','Tick the months you still need. This is your last chance to ask.');
    get('choices').replaceChildren();
    if (reply) {
      showReplyPicker('first',first,plan.replies,branch,t('首封回信 · 本国','First reply · home'),chooseFirst);
      if (final) showReplyPicker('second',second,last,selectedLast,t('末封回信 · 本国','Last reply · home'),i => {
        selectedLast=i;
        render('second');
      });
    }
    showGrid(seen,group[0],locked);
    get('send').hidden = !!settled;
    get('fill').hidden = !reply || !!locked;
    for (const b of get('answers').children) {
      b.setAttribute('aria-pressed', !!reply && first===1 && b.value===String(reply.group[0].x[0]));
    }
    describe();
    result(group,seen,reply);
    if (focus) get(focus).focus();
  }

  function chooseFirst(i) {
    branch=i;
    last=null;
    second=0;
    render('first');
  }

  get('skip').onclick = get('send').onclick = () => {
    if (last!==null) {
      last=null;
      render('step');
    } else if (branch===null) {
      branch=0;
      render('step');
    } else {
      const rows = book.plans[first].replies[branch].group;
      last = partition(rows,book.cols[second]).map(group => ({
        group, need:group.some(r => r.pass!==group[0].pass)
      }));
      last.sort((a,b) => b.need-a.need || b.group.length-a.group.length);
      selectedLast=0;
      render('result');
    }
  };
  get('fill').onclick = () => {
    second = book.plans[first].replies[branch].next;
    render('send');
  };

  function reset() {
    first=second=0;
    branch=last=null;
    get('check').open=false;
    render();
  }
  function switchBook() {
    const id = get('case').value;
    book = ledger(examples[id]);
    get('route').hidden = id !== 'compact';
    get('answers').replaceChildren();
    if (id==='compact') {
      const choices = book.plans[1].replies;
      for (let x=0; x<=book.totals[0]; x++) {
        const i = choices.findIndex(r => r.group[0].x[0]===x);
        if (i<0) continue;
        const b = node('button', String(x));
        b.type = 'button';
        b.value = String(x);
        b.setAttribute('aria-label',t('重放 A 月本国组 '+x+' 夜','Replay A with '+x+' home nights'));
        b.onclick = () => {
          first=1;
          branch=i;
          last=null;
          second=choices[i].next;
          render();
        };
        get('answers').append(b);
      }
    }
    const {totals,home,rank,target:[a,b]} = book;
    get('totals').textContent = t('本国共 '+home+' 夜，境外共 '+(sum(totals)-home)+' 夜。','Home guests stayed '+home+' nights in all. Guests from abroad stayed '+(sum(totals)-home)+'.');
    get('goal').textContent = t('各取自己最旺的'+(rank===2?'两':'三')+'个月。本国住够 '+a+' 夜，境外也住够 '+b+' 夜了吗？',
      'Each group picks its '+rank+' busiest months. Do home guests reach '+a+' nights and guests from abroad reach '+b+'?');
    reset();
  }
  get('reset').onclick = () => { reset(); get('step').focus(); };
  const requested = new URLSearchParams(location.search).get('ledger');
  if (Object.hasOwn(examples,requested)) get('case').value=requested;
  get('case').onchange = () => {
    switchBook();
    const url = new URL(location.href);
    url.searchParams.set('ledger', get('case').value);
    url.hash='batches';
    try { history.replaceState(null,'',url); } catch {}
  };
  switchBook();
  desk.hidden=false;
})();
