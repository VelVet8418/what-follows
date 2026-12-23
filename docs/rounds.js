/* Interactive replay of the two certificates. All ledgers are synthetic.
   SPDX-License-Identifier: MIT */
'use strict';
(() => {
  const {sum,letter,second,accepts,ledger,route,play,scores}=mailProof;
  const params=new URLSearchParams(location.search);
  const labels=q=>q.map(letter).join('');
  let n=Number(params.get('n')), b, d, mode, serial, count, letters, chosen;
  const put=(selector,value)=>$(selector).textContent=value;
  const press=(button,active)=>button.setAttribute('aria-pressed',String(active));
  const make=(name,txt,cls)=>textNode(name,txt,cls);
  function setBook(number) {
    n=number;
    b=roundBooks[n];
    d=n-2;
    mode='short';
    serial=b.examples[1];
    count=0; letters=[]; chosen=[];
    put('#hook',t(n+' 个月的账。能寄 '+d+' 封信，'+d+' 问就能保证答对。只寄 '+(d-1)+' 封，就得准备 '+(d+1)+' 问。',
      'For '+n+' months, '+d+' letters guarantee a decision in '+d+' questions. With just '+(d-1)+' letters you need '+(d+1)+' questions.'));
    put('#bookname',t(n+' 个月，'+num(b.count)+' 种分法',n+' months, '+num(b.count)+' ledgers'));
    put('#rule',t('本国客人共住 '+b.r+' 夜，境外客人共住 '+(sum(b.c)-b.r)+' 夜。两组各取自己最忙的三个月，总数能否分别达到 '+b.u+' 夜和 '+b.v+' 夜？',
      'Home guests stayed '+b.r+' nights in all, visitors from abroad '+(sum(b.c)-b.r)+'. Take each group’s three busiest months separately. Do they reach '+b.u+' and '+b.v+' nights respectively?'));
    put('#short',t('试着少寄一封','One letter less'));
    put('#long',t('跟着策略寄 '+d+' 封','Allow '+d+' letters'));
    $$('#matrix button').forEach(btn=>press(btn,Number(btn.dataset.n)===n));
    $$('#summary tbody tr').forEach(tr=>tr.classList.toggle('picked',Number(tr.dataset.n)===n));
    $('#months').style.setProperty('--n',n);
    $('#months').style.setProperty('--small',n===5?5:Math.ceil(n/2));
    $('#serial').max=b.count;
    put('#limit','/ '+num(b.count));
  }

  for(const [key,book] of Object.entries(roundBooks)) {
    const size=Number(key), depth=size-2;
    const line=make('button','','strip');
    line.dataset.n=key;
    line.append(make('span',t(key+' 个月',key+' mo.')));
    const values=Array.from({length:depth},(_,j)=>j===depth-1?depth:depth+1);
    values.forEach((k,j)=>line.append(make('b',k,j===depth-1?'cheap':'')));
    line.setAttribute('aria-label',t(key+' 个月，最多寄 1 至 '+depth+' 封信，最少邮票依次为 '+values.join('、'),
      key+' months. Minimum stamps for 1 through '+depth+' letters, '+values.join(', ')));
    line.onclick=()=>{setBook(size); render()};
    $('#matrix').append(line);
    const tr=make('tr','');
    tr.dataset.n=key;
    [key,num(book.count),num(book.passed),book.starts.split('').join(' · '),depth].forEach((v,j)=>{
      const cell=make(j?'td':'th',v);
      if (!j) cell.scope='row';
      tr.append(cell);
    });
    $('#summary tbody').append(tr);
  }
  function slip(x,mark) {
    const y=second(b,x), ok=accepts(b,x), [u,v]=scores(b,x);
    const article=make('article','',ok?'pass':'miss');
    const check=(a,k)=>a+(a>=k?' ≥ ':' < ')+k;
    article.append(make('strong',ok?t('✓ 两组都达标','✓ Both pass'):t('× 未能同时达标','× Fails the joint test')));
    article.append(make('p',t('前三名合计　','Top three　')+check(u,b.u)+'　/　'+check(v,b.v)));
    const table=document.createElement('table');
    [b.c.map((_,i)=>letter(i)),x,y,b.c].forEach((row,k)=>{
      const tr=table.insertRow();
      const title=make('th',[t('月','Mo.'),t('本国','Home'),t('境外','Away'),t('合计','Total')][k]);
      title.scope='row'; tr.append(title);
      row.forEach((v,i)=>{
        const cell=make(k?'td':'th',v,mark[i]>=0?'asked':'');
        if (!k) cell.scope='col';
        tr.append(cell);
      });
    });
    article.append(table);
    return article;
  }

  function position() {
    if (mode==='short') return {...play(b,letters),lists:letters};
    const x=ledger(b,serial);
    const {path,pass}=route(b,x);
    const lists=path.slice(0,count).map(i=>[i]);
    const mark=x.map((v,i)=>lists.some(([j])=>j===i)?v:-1);
    return {lists,mark,rounds:d-count,left:d-count,next:path[count],pass,pair:count===path.length?[x]:null};
  }

  function permalink(s) {
    const url=new URL(location.href);
    url.search='';
    url.searchParams.set('lang',t('zh','en'));
    url.searchParams.set('n',n);
    if (mode==='short') {
      if (s.lists.length) url.searchParams.set('mail',s.lists.map(labels).join('-'));
    } else {
      url.searchParams.set('row',serial);
      url.searchParams.set('step',count);
    }
    url.hash='play';
    $('#share').href=url.href;
    $('#lang').dataset.search=url.search;
  }
  function showResult(s) {
    $('#result').hidden=!s.pair;
    $('#slips').replaceChildren();
    if (!s.pair) return;
    if (mode==='short') {
      put('#verdict',t('回信相同，答案相反。','Same replies, opposite verdicts.'));
      put('#reason',(!s.rounds?t('信已用完。','No letters left. '):t('邮票已用完。','No stamps left. '))+
        t('下面两本账都符合你收到的每一封回信。再多备一枚邮票，就能一次问完任意 '+(n-1)+' 个月，用合计推出最后一个月。',
          'Both ledgers fit every reply. With one more stamp, you can ask for any '+(n-1)+' months at once and infer the last from the totals.'));
    } else {
      put('#verdict',s.pass?t('两组都达标。','Both groups pass.'):t('未能同时达标。','The joint test fails.'));
      put('#reason',t('第 '+num(serial)+' 本账用了 '+count+' 问。任何与这些回答相符的账本，结论都一样。下面是拆封后的全账。',
        'Ledger '+num(serial)+' took '+count+' questions. Every ledger matching these replies has the same verdict. Here is the original ledger.'));
    }
    for (const x of s.pair) $('#slips').append(slip(x,s.mark));
    put('#reading',t('绿底标出已问月份。两行分别选前三名，所选月份可以不同。','Shaded months were queried. Each group can have different top months.'));
  }

  function render(focus) {
    const s=position(), busy=mode==='short', over=!!s.pair;
    press($('#short'),busy);press($('#long'),!busy);
    $('#sample').hidden=busy;
    $('#serial').value=serial;
    put('#funds',t('还可寄 '+s.rounds+' 封　余 '+s.left+' 枚邮票',
      s.rounds+(s.rounds===1?' letter':' letters')+' left · '+s.left+(s.left===1?' stamp':' stamps')+' left'));
    put('#tip',over?t('所有回信都已列在下方。','The replies are listed below.'):
      busy?t('任选 1 至 '+s.left+' 个月写进同一封信。店主会如实回答，并尽量让你难以判断。','Choose 1 to '+s.left+' months for this letter. The keeper gives a truthful reply that keeps the decision open.'):
        t('信封已封好。根据先前的回信，策略下一问选 '+letter(s.next)+' 月。','The ledger is sealed. The strategy now asks about '+letter(s.next)+'.'));
    $('#months').replaceChildren();
    b.c.forEach((cap,i)=>{
      const field=make('button','');
      const known=s.mark[i]>=0, picked=chosen.includes(i);
      const split=known?s.mark[i]+' / '+(cap-s.mark[i]):'—';
      field.dataset.i=i;
      field.disabled=!busy || over || known || (!picked && chosen.length>=s.left);
      if (known) field.className='known';
      else if (!busy && s.next===i) field.className='up';
      if (busy && !known && !over) press(field,picked);
      field.append(make('strong',letter(i)),make('b',cap),make('span',split));
      field.setAttribute('aria-label',t(letter(i)+' 月，合计 '+cap,letter(i)+', total '+cap)+
        (known?t('，本国和境外分别为 ',', home and abroad ')+split:''));
      field.onclick=()=>{
        chosen=picked?chosen.filter(k=>k!==i):[...chosen,i].sort((a,b)=>a-b);
        render(i);
      };
      $('#months').append(field);
    });
    if (focus!==undefined) $$('#months button')[focus].focus({preventScroll:true});
    $('#post').hidden=over;
    $('#post').disabled=over || (busy && !chosen.length);
    put('#post',over?'':busy?t('寄出这封信','Send letter')+(chosen.length?' · '+labels(chosen):''):
      t('问 '+letter(s.next)+' 月','Ask about '+letter(s.next)));
    $('#back').disabled=!s.lists.length && !chosen.length;
    $('#trace').replaceChildren();
    s.lists.forEach((q,k)=>{
      const answers=q.map(i=>letter(i)+'='+s.mark[i]).join(', ');
      $('#trace').append(make('span',(k+1)+'　'+answers));
    });
    const status=over?(busy?t('两种答案仍有可能。','Both verdicts remain possible.'):t('现在能确定答案了。','The answer is determined.')):
      chosen.length?t('已选 '+labels(chosen)+'，将用 '+chosen.length+' 枚邮票。','Selected '+labels(chosen)+' · '+chosen.length+(chosen.length===1?' stamp':' stamps')):
      s.lists.length?t('最新回信（本国夜数）　','Last reply (home nights)　')+s.lists.at(-1).map(i=>letter(i)+'='+s.mark[i]).join(', '):
      busy?t('用 '+d+' 枚邮票试试，能否省下一封信？','Can you save a letter with '+d+' stamps?'):
        t('按编号选账，或试一条要问满 '+d+' 次的路径。','Choose a number or try a path taking all '+d+' questions.');
    put('#live',status);
    showResult(s);
    permalink(s);
  }
  function reset() {letters=[]; chosen=[]; count=0;render()}
  $('#short').onclick=()=>{mode='short';render()};
  $('#long').onclick=()=>{mode='long';chosen=[];render()};
  $('#post').onclick=()=>{
    if (mode==='short') {letters.push(chosen);chosen=[]}
    else count++;
    render();
    if ($('#result').hidden && mode==='short') {
      const free=$('#months button:enabled');
      if (free) free.focus({preventScroll:true});
    }
    if (!$('#result').hidden) {
      $('#back').focus({preventScroll:true});
      $('#result').scrollIntoView({block:'nearest'});
    }
  };
  $('#back').onclick=()=>{
    if (mode==='long') count--;
    else if (chosen.length) chosen=[];
    else letters.pop();
    render();
  };
  $('#reset').onclick=reset;
  function loadRow(v) {serial=v;count=0;render()}
  $('#open').onsubmit=e=>{e.preventDefault();loadRow($('#serial').valueAsNumber)};
  $('#yes').onclick=()=>loadRow(b.examples[1]);
  $('#no').onclick=()=>loadRow(b.examples[0]);
  $('#save').onclick=()=>{
    const s=position();
    const record={synthetic:true,columns:b.c,totals:[b.r,sum(b.c)-b.r],cutoffs:[b.u,b.v],
      lettersAllowed:mode==='short'?d-1:d,stampBudget:d,ledger:mode==='long'?serial:null,
      replies:s.lists.map(q=>Object.fromEntries(q.map(i=>[letter(i),s.mark[i]]))),
      remaining:{letters:s.rounds,stamps:s.left},completions:s.pair?.map(x=>
        ({home:x,abroad:second(b,x),topThree:scores(b,x),pass:accepts(b,x)}))||[]};
    const url=URL.createObjectURL(new Blob([JSON.stringify(record,null,2)+'\n'],{type:'application/json'}));
    const a=document.createElement('a');
    a.href=url; a.download='rounds-'+n+'.json'; a.click();
    setTimeout(()=>URL.revokeObjectURL(url),5000);
  };

  setBook(Object.hasOwn(roundBooks,n)?n:9);
  try {
    if (params.has('row')) {
      const r=Number(params.get('row')), steps=Number(params.get('step'));
      const result=route(b,ledger(b,r));
      if (Number.isInteger(steps) && steps>=0 && steps<=result.path.length) {
        mode='long'; serial=r; count=steps;
      }
    } else if (params.has('mail')) {
      const value=params.get('mail');
      if (/^[A-I]{1,7}(-[A-I]{1,7}){0,5}$/.test(value)) {
        const q=value.split('-').map(list=>[...list].map(c=>c.charCodeAt(0)-65));
        play(b,q);
        letters=q;
      }
    }
  } catch (e) {
    if (!(e instanceof RangeError)) throw e;
    setBook(n);
  }
  render();
})();
