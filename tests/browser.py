"""Optional Playwright checks. Run without flags against a temporary loopback server."""
from argparse import ArgumentParser
from contextlib import contextmanager
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import threading
from urllib.parse import parse_qs, urlsplit
from playwright.sync_api import sync_playwright

SITE = Path(__file__).resolve().parents[1]/'docs'
PAGES = ('index','questions','six','rounds','inn','atlas','windows','august','records','calendar','field','library','review','fairness','disclosure','hotel','community','read','read-en')


def need(value, reason):
    if not value:
        raise AssertionError(reason)


class Quiet(SimpleHTTPRequestHandler):
    def log_message(self,*args):
        pass


@contextmanager
def server(base):
    if base:
        yield base.rstrip('/')+'/'
        return
    http = ThreadingHTTPServer(('127.0.0.1',0),partial(Quiet,directory=SITE))
    thread = threading.Thread(target=http.serve_forever,daemon=True)
    thread.start()
    try:
        yield f'http://127.0.0.1:{http.server_port}/'
    finally:
        http.shutdown()
        http.server_close()


def inspect(page, name, width, lang):
    page.evaluate("document.fonts.ready")
    sizes=page.evaluate("() => [innerWidth, document.documentElement.scrollWidth]")
    need(sizes[1]<=sizes[0]+1, f'{name} {width} {lang} horizontal overflow {sizes}')
    expected='en' if name=='read-en' or lang=='en' else 'zh-CN'
    need(page.locator('html').get_attribute('lang')==expected, 'Wrong document language')
    need(page.locator('main').count()==1 and page.locator('h1:visible').count()==1,'Heading missing')
    if name!='read-en':
        need(page.locator('#masthead .brand').count()==1,'Common navigation missing')
        if width<850:
            page.locator('#menu').click()
            need(page.locator('#nav').is_visible(),'Menu failed to open')
            page.keyboard.press('Escape')
            need(not page.locator('#nav').is_visible(),'Menu failed to close')
    need(page.evaluate('''() => [...document.querySelectorAll("a[href]")].every(a=>
        !a.href.includes("?lang=en?")&&!a.href.includes("undefined"))'''),'Malformed link')


def check_language_switch(page, before):
    # The old document can disappear before the new <html> exists.
    # Wait for the requested destination, then check the language it rendered.
    target = 'zh' if before == 'en' else 'en'
    expected = 'zh-CN' if target == 'zh' else 'en'
    page.wait_for_url(lambda url: parse_qs(urlsplit(url).query).get('lang') == [target],
                      wait_until='load')
    need(page.locator('html').get_attribute('lang') == expected, 'Language switch failed')


def interactions(page, name, tmp):
    loc=page.locator
    moving=not page.evaluate("document.documentElement.classList.contains('still')")
    def press_button(target):
        if not moving:
            target.click()
            return
        # Aim once the previous scroll and any movement of the test target end.
        # An extra automatic scroll on pointer down can miss the control in WebKit.
        target.wait_for(state='visible')
        target.evaluate("""el => {
            const r = el.getBoundingClientRect();
            if (r.top < 0 || r.bottom > innerHeight || r.left < 0 || r.right > innerWidth)
                el.scrollIntoView({behavior:'instant', block:'center', inline:'nearest'});
        }""")
        point=target.evaluate("""el => new Promise((resolve,reject) => {
            const start = performance.now();
            let prev, changed = start;
            function frame(now) {
                const box = el.getBoundingClientRect();
                const x = box.left + box.width/2, y = box.top + box.height/2;
                if (!prev || x !== prev.x || y !== prev.y) { prev = {x,y}; changed = now }
                if (now - changed > 120 && !el.matches(':disabled') &&
                    el.contains(document.elementFromPoint(x,y))) return resolve(prev);
                if (now - start > 5000) return reject(new Error('Button did not settle '+el.outerHTML.slice(0,100)));
                if (now - changed > 400) el.scrollIntoView({behavior:'instant', block:'center'});
                requestAnimationFrame(frame);
            }
            requestAnimationFrame(frame);
        })""")
        page.mouse.click(point['x'],point['y'])
    def click(q):
        press_button(loc(q).first)
    def text(q):
        return loc(q).first.inner_text()
    def download(q,filename):
        with page.expect_download(timeout=30000) as ctx:
            click(q)
        item=ctx.value
        dest=tmp/filename
        item.save_as(dest)
        return dest.read_text(encoding='utf8')
    if name=='index':
        click('#board')
        if page.evaluate('document.documentElement.classList.contains("still")'):
            page.wait_for_function("Math.abs(document.querySelector('#book').getBoundingClientRect().top)<100")
        else:
            page.wait_for_function("document.activeElement === document.querySelector('#inside a')")
            click('#inside a')
        click('[data-guess="?"]')
        need(loc('#answer a').count()==1,'No reply')
        for n,dirs in [(0,'↓↑↑'),(11649,'↓↓↑'),(11650,'↓↓↓'),(12000,'↓↓↓'),(13019,'↓↓↓'),(13020,'↓↑↓')]:
            click(f'[data-set="{n}"]') if n in (0,12000) else page.evaluate(f'''()=>document.querySelector('[data-set="{n}"]').click()''')
            got=''.join(s[-1] for s in loc('#charts strong').all_text_contents())
            need(dirs==got, f'Unexpected swap result {n} {got}')
            need('22.850%' in text('#charts strong'), 'Overall peak changed')
        click('[data-set="0"]')
        need(loc('#doors button').count()==12,'Missing months')
        for i in (0,5,6,11):
            press_button(loc('#doors button').nth(i))
            click('#clue button')
            if i==6:
                need(loc('#bound').get_attribute('open') is not None and '76,707' in text('#clue'),'July proof')
            else:
                need(loc('#clue tr').count()==14,'Missing alternative')
        need(loc('#cases tr').count()==6,'EU screen')
        need(loc('.destinations button').count()==4,'Four stops')
        need(page.evaluate('new Set(JOURNEY.flat().map(p=>p.file)).size')==49,'49 photographs')
        for i,slug,first in [(1,'calendar','30'),(2,'august','38'),(3,'hotel','44'),(0,'field','01')]:
            click(f'[data-stop="{i}"]')
            need(slug+'.html' in loc('#continue').get_attribute('href') and text('#filmnumber').startswith(first),'Change place')
        click('#laststill')
        need(text('#filmnumber').startswith('49') and 'hotel.html' in loc('#continue').get_attribute('href'),'Last frame')
        click('#openstill')
        need(loc('#slidebox').is_visible() and text('#reel').startswith('49'),'Open photograph')
        click('#lightnext')
        need(text('#reel').startswith('01') and 'Alfvanbeem' in text('#slidecredit'),'Original photo')
        page.keyboard.press('ArrowRight')
        need(text('#reel').startswith('02'),'Advance with keyboard')
        page.keyboard.press('Escape')
        loc('#slidebox').wait_for(state='hidden')
        loc('button[data-stop="0"]').press('ArrowRight')
        need(text('#filmnumber').startswith('30'),'Next chapter')
    elif name=='atlas':
        need('1,136' in text('#total-stars') and loc('#special button').count()==5, 'Atlas size')
        for key,count in [('adjacent2',3),('top3',11),('top1',9),('top2',5)]:
            click(f'[data-rule="{key}"]')
            need(loc('#special button').count()==count, key)
        for key,count in [('4',7),('5',2),('6',3),('7',5),('8',6)]:
            loc('#extras').select_option(key)
            need(loc('#special button').count()==count,'extras '+key)
        click('[data-rule="adjacent2"]')
        need('0.6486' in text('#delta'),'Saarland adjacent case')
        loc('#period').select_option('2020')
        need('211' in text('#total-stars'),'Period selector')
        click('#pin')
        click('#forwardstar')
        need(text('#place')!='Saarland','Gold point selector')
        loc('#searchplace').fill('Saarland')
        need(loc('#list button').count()==5,'Atlas search')
        click('#list button')
        click('#nights summary')
        need(len(json.loads(download('#download','nights.json'))['monthly_guest_nights'])==2,'download pair')
    elif name=='windows':
        need(loc('#pair option').count()==1137 and text('#proved')=='515','Evidence coverage')
        need('373,513' in text('#limits') and '117,827' in text('#limits'),'July floors')
        click('#switch button:nth-child(2)')
        need('117,827' in text('#explain'),'Foreign witness')
        click('#ten')
        need(loc('#months button[aria-pressed=true]').count()==10 and
             loc('#switch button').count()==0 and loc('#complete').is_visible(),'Ten still ambiguous')
        click('#july')
        click('#complete')
        need(loc('#months button[aria-pressed=true]').count()==3 and
             not loc('#complete').is_visible() and '450,757' in text('#limits'),'Exact three')
        report=json.loads(download('#save','result.json'))
        need(report['certified'] and len(report['all_inclusion_minimal_sets'])==4,'Certificate download')
        check=json.loads(download('#saveinput','input.json'))
        need(check['known']==[6,7,8] and check['current'][1][6]==76707,'Python input')
        click('#clear')
        press_button(loc('#months button').nth(6))
        need('mask=64' in loc('#perma').get_attribute('href'),'Public link')
        loc('#rank').select_option('12')
        need(text('#proved')=='0' and loc('#shortest').is_disabled(),'All-month peak')
        loc('#pair').select_option('FRF1-2023')
        loc('#rank').select_option('2')
        click('#shortest')
        need(json.loads(download('#saveinput','fr.json'))['known']==[7,8,12],'Alsace')
        click('#pattern')
        click('#saar')
        need(text('#proved')=='515' and loc('#ledger tr.kept').count()==3,'Restore Saarland')
        click('#try-own')
        loc('#input').fill('{"baseline":123}')
        click('#apply')
        need(bool(text('#error')),'Invalid data accepted')
        click('#example')
        click('#apply')
        need(not loc('#perma').is_visible() and 'mask=' not in page.url and 'pair=' not in page.url,
             'Input must stay local')
        need(text('#proved')!='0' and loc('#pair').input_value()=='local','Synthetic data')
        click('#shortest')
        need(json.loads(download('#save','local.json'))['certified'],'Local evidence')
    elif name=='august':
        click('#split-detail summary')
        loc('#aug-table .real').wait_for()
        need('347,313' in text('#aug-table .real') and '226,092' in text('#aug-table .real'),'Real July split')
        for preset,x,n in [('home',444334,1),('abroad',208283,1),('half',280857,0)]:
            click(f'[data-preset={preset}]')
            need(loc('#allocation').input_value()==str(x) and text('#west')==f'{x:,}' and text('#east')==f'{561714-x:,}','August share')
            need(loc('#missing span.met').count()==n and f'{x:,}' in text('#aug-table tr.move'),'August construction')
        loc('#allocation').press('ArrowLeft')
        need(text('#west')=='280,856','August keyboard')
        for j in (11,0,6,5,4,8,2,1,3,7):
            press_button(loc('#months button').nth(j))
        need(loc('#twins').is_visible() and loc('#months .secret').count()==2,'Ten letters')
        for j,k in enumerate(['629,303','629,304']):
            need(k in loc('#twins table .peakrow').nth(j).inner_text(),'One guest-night apart')
        click('#undo')
        need(loc('#twins').is_hidden() and text('#tally')=='9 / 10','Undo last question')
        click('#clear')
        need(text('#tally')=='0 / 10' and not loc('#months .known').count(),'Reset letters')
        click('#fill')
        need(loc('#twins').is_visible() and loc('#twins tr.move').count()==4,'Rebuild the final two tables')
        need(loc('#rail figure').count()==6 and loc('#rail figcaption a').count()>=18,'Durbuy photos')
        click('#after')
        page.wait_for_function("document.querySelector('#frame').textContent.startsWith('02')")
        loc('#rail').press('ArrowLeft')
        page.wait_for_function("document.querySelector('#frame').textContent.startsWith('01')")
    elif name=='records':
        def decision(status,n):
            need(loc('#sheet').get_attribute('data-decision')==status and
                 loc('#months [aria-pressed=true]').count()==n,f'Expected {status} with {n} months')
        need(loc('#pair option').count()==1136 and loc('#pair').input_value()=='BE34-2021','Belgium default')
        decision('joint',1)
        need('mask=64' in loc('#permalink').get_attribute('href'),'July link')
        click('#examples summary')
        need(loc('#example tr.real').count()==1 and '347,313' in text('#example .real'),'July evidence')
        click('[data-view=for]')
        need('629,304' in text('#example tfoot'),'Foreign target')
        click('#another')
        decision('joint',1)
        need('mask=128' in loc('#permalink').get_attribute('href'),'Other shortest evidence')
        click('#none')
        decision('open',0)
        need(loc('[data-view=both]').count()==loc('[data-view=fail]').count()==1,'Constructed examples')
        press_button(loc('#months button').nth(6))
        decision('joint',1)
        obj=json.loads(download('#download','evidence.json'))
        need(obj['mask']==64 and obj['answers'][0][6]==347313 and obj['answers'][0].count(None)==11,'Partial export')
        need(obj['hypothetical_examples']['both'] is None and obj['possible_separately']==[True,True],'Exclusion')
        click('#fixed')
        decision('no',11)
        click('#every')
        decision('no',12)
        for k,state,n in [('DEC0-2024','yes',3),('BE22-2021','joint',0),('ES62-2020','joint',4),('AT13-2023','no',11)]:
            click(f'[data-case="{k}"]')
            decision(state,n)
            need(k in loc('#actual').get_attribute('href'),'Original table link')
        loc('#category').select_option('joint')
        need(loc('#pair option').count()==81,'Obligate joint comparisons')
        loc('#place').fill('BE34')
        need(loc('#pair').input_value()=='BE34-2021','Locate BE34')
        loc('#place').fill('No place with this name')
        need(loc('#sheet').is_hidden() and loc('#empty').is_visible(),'Empty results')
        click('#restore')
        click('[data-mode=F]')
        need(text('#streets button:last-child span')=='811','Fixed histogram')
        click('#streets button:last-child')
        need(loc('#pair option').count()==811,'Fixed F = 11')
        click('[data-mode=C]')
        click('#streets button:nth-child(3)')
        need(loc('#pair option').count()==360,'Minimum C = 2')
        loc('#category').select_option('yes')
        need(loc('#pair option').count()==102,'Two disclosures for a positive')
        loc('#pair').select_option(index=0)
        click('#next')
        need(text('#matches')=='2 / 102','Next')
        click('#prev')
        need(text('#matches')=='1 / 102','Previous')
        click('#none')
        decision('open',0)
        uri=loc('#permalink').get_attribute('href')
        page.goto(uri)
        decision('open',0)
        click('#short')
        decision('yes',2)
    elif name=='calendar':
        need(loc('#cohort option').count()==891 and '+0.5923' in text('#difference'),'Three-year coverage')
        click('#season')
        page.wait_for_function('document.querySelector("#summer").getAttribute("aria-hidden")==="false"')
        click('#crossing a[href="#dial"]')
        need('−1.3400' in text('#difference') and '38,735,651' in text('#pair'),'July comparison')
        need('345' in text('#scope') and '153' in text('#stable'),'Cohort result')
        result=json.loads(download('#save','calendar.json'))
        need(len(result['monthly'])==36 and len(result['comparisons'])==12 and
             result['comparisons'][6]['series'][0]['second']['peak_months']==['2024-08','2025-02'],
             'Winter dates')
        loc('#bezel').press('ArrowRight')
        need(loc('#bezel').get_attribute('aria-valuenow')=='8','Rotate right')
        loc('#bezel').press('Home')
        need('+0.5923' in text('#difference'),'January')
        click('#saarland')
        need('−0.0433' in text('#difference') and '219' in text('#stable'),'Saarland, same end years')
        click('[data-row="1"]')
        need('+0.3843' in text('#difference'),'Domestic change')
        click('[data-peak="adjacent2"]')
        need('−0.6486' in text('#difference') and '175' in text('#stable'),'Consecutive pair')
        click('[data-set-month="6"]')
        need('−0.3257' in text('#difference') and 'month=7' in loc('#permalink').get_attribute('href'),
             'Shifted adjacent')
        loc('#cohort').select_option('FRF1-2023')
        click('[data-align=start]')
        click('[data-peak=top2]')
        click('#bars button')
        click('#survey details summary')
        need(loc('#try button').count()==2,'Aligned reversals')
        click('#try button')
        need(loc('#observed tr').count()==37,'Source table')
        for i in range(4):
            click(f'[data-spread="{i}"]')
            need(loc('#photos figure').count()==2 and loc('#photos .credit a').count()==4,'Photo spread')
            need(page.evaluate('''async()=>{const images=[...document.querySelectorAll('#photos img')];
                for(const im of images){im.loading='eager';await im.decode()}
                return images.every(im=>im.naturalWidth===1920)}'''),'Full images')
    elif name=='questions':
        need('334' in text('#state'),'Enumeration')
        click('#hint')
        need('A' in text('#extra'),'Hint')
        click('#columns button')
        for i in range(2):
            if loc('#hint').is_disabled():
                break
            click('#hint')
            index=page.evaluate("solve(remaining).opts[0]")
            press_button(loc('#columns button').nth(index))
        need(loc('#compare table').count()==1,'No optimum completion')
        click('#undo')
        click('#reset')
        loc('#reply').select_option('manual')
        click('#columns button')
        press_button(loc('#branch button').nth(1))
        need(loc('#hint').is_disabled(),'A=1 should decide')
        click('[data-play=fixed]')
        for i in range(4):
            press_button(loc('#columns button').nth(i))
        click('#inspect')
        need(loc('#compare table').count()==2,'No fixed-list counterexample')
        press_button(loc('#columns button').nth(4))
        click('#inspect')
        need('334' in text('#state') and loc('#compare table').count()==0,'Fixed five should pass')
        click('[data-play=cert]')
        for i in [0,4]:
            press_button(loc('#columns button').nth(i))
        click('#inspect')
        need(loc('#compare table').count()==0,'Positive pair failed')
        for i in range(4):
            click('#witness')
        need(page.evaluate("fixedOrders[0].length===5 && opt.d===3 && tableaux.length===334"), 'Exhaustive query costs')
        click('#post-grid [value=B]')
        click('#post-send')
        need(loc('#post-first option').count()==4 and '4' in text('#post-result'),'Five months, first reply')
        click('#post-grid [value=A]')
        click('#post-send')
        need(loc('#post-proof table').count()==2,'Missing two-letter witnesses')
        click('#post-send')
        click('#post-fill')
        click('#post-send')
        need(loc('#post-proof table').count()==0 and '4' in text('#post-fee'),'Shortest follow-up failed')
        loc('#post-case').select_option('seven')
        click('#post-grid [value=A]')
        click('#post-send')
        need('3' in text('#post-result') and loc('#post-first option').count()==5,'Seven months, first A')
        loc('#post-first').select_option(label='A=1')
        need(loc('#post-send').is_hidden(),'No second letter needed after A=1')
        loc('#post-case').select_option('three')
        click('#post-check summary')
        need('48' in text('#post-best') and '26' in text('#post-best'),'Three-month peaks')
        loc('#post-case').select_option('compact')
        click('#post-check summary')
        need('174' in text('#post-best') and '7' in text('#post-best'),'Compact ledger')
        for a in range(10):
            click(f'#post-answers [value="{a}"]')
            next_month={5:'B',6:'C',8:'D'}.get(a)
            need(loc(f'#post-answers [value="{a}"][aria-pressed=true]').count()==1, 'Replay reply')
            if not next_month:
                need(loc('#post-send').is_hidden(),'A alone should decide')
            else:
                need(loc(f'#post-grid input[value={next_month}]:checked').count()==1, 'Follow-up changed')
                click('#post-send')
                need(loc('#post-proof table').count()==0 and '2' in text('#post-fee'),'Second stamp failed')
    elif name=='six':
        need(loc('a[href$="/tourism/adaptivity/batches/triple/nine"]').count()==1,
             'Nine-column proof link')
        need(loc('#columns button').count()==10 and loc('#marks button').count()==848,'Ten-column inputs')
        need(loc('#marks [data-n="7"]').count()==166 and loc('#marks [data-n="9"]').count()==106,'Complete census')
        click('#suggest')
        click('#send')
        need('0 / 3' in text('#columns button:nth-child(5)'),'Reply to E')
        click('#suggest')
        need(loc('#stamps i.paid').count()==6,'All six stamps')
        click('#send')
        need(loc('#paired tr.flipped').count()==4 and loc('#paired tr.known').count()==12,'Adjacent witnesses')
        case=json.loads(download('#save','six.json'))
        need(case['first']=={'E':[0,3]} and case['stamps_used']==6 and
             case['minimum_total_for_first_answers']==7 and
             [a['passes'] for a in case['ledgers']]==[True,False],'Exported witness')
        replay=loc('#share').get_attribute('href')
        page.goto(replay)
        need(loc('#result').is_visible() and loc('#paired tr.flipped').count()==4,'Reload postal answer')
        click('#edit')
        click('#restart')
        click('#send')
        click('#send')
        need(loc('#paired tr.known').count()==0,'Two blank letters')
        click('#edit')
        click('#restart')
        for i in range(6):
            press_button(loc('#columns button').nth(i))
        click('#send')
        need(loc('#columns button:enabled').count()==0,'No stamps left')
        click('#send')
        need(loc('#paired tr.known').count()==12,'Six stamps in first letter')
        for i,n in enumerate((5,5,5,5,5,3)):
            loc('#book').select_option(str(i))
            need('E' in text('#next'),'Gate')
            for _ in range(n):
                click('#next')
            need(loc('#route-list .read').count()==n and loc('#route-list .next').count()==0,'Sequential route')
            click('#back')
            need(loc('#route-list .next').count()==1,'Replay a decision')
        click('#random')
        click('#openbook summary')
        need(loc('#fulltable tbody tr').count()==10,'An entire ledger')
        press_button(loc('#marks button').first)
        page.keyboard.press('ArrowRight')
        need(loc('#marks button').nth(1).get_attribute('aria-pressed')=='true','Keyboard letter')
        click('#next-mark')
        need('003' in text('#serial'),'Next list')
        click('#try')
        need(loc('#columns [data-state=revealed]').count()==1,'Try the selected first letter')
        # A fixed F,G reply in each of three synthetic thirteen-column books.
        click('.jump-mail')
        need(loc('#parcels button').count()==13 and
             loc('#parcels button:disabled').count()==2,'First two replies')
        need(loc('#parcels button[data-state=revealed] span:last-child').all_text_contents()==['0 / 3']*2,
             'Zero home counts in F and G')
        for k,d,f,n,yes in ((1,9,12,'7,621,525',41),(2,8,11,'5,547,784',36),(3,7,10,'4,011,983',31)):
            click(f'#volumes [data-unit="{k}"]')
            need(n in text('#census') and str(yes) in text('#census'),'Thirteen-column census')
            need(loc('#tariffs strong').all_inner_texts()==list(map(str,(d,10,f))) and
                 loc('#tariffs i').count()==d+10+f,'Stamp counts')
            need(loc('#tariffs strong').evaluate_all("""els=>els.every(e=>
                 e.scrollWidth<=e.clientWidth+1 && e.clientHeight<=parseFloat(getComputedStyle(e).lineHeight)+1)"""),
                 'Broken stamp number')
            need(text('#parcels [data-column=K] strong')==('1' if k==3 else '2'),'Tail capacity')
        loc('#parcels [data-column=C]').press('Space')
        need(loc('#parcels [data-state=chosen]').count()==1,'Keyboard column')
        click('#clear-letter')
        click('#sample-letter')
        need(loc('#parcels [data-state=chosen]').count()==7 and
             loc('#parcels button:enabled').count()==7,'Nine-stamp limit')
        click('#post-letter')
        need(loc('#parcels [data-state=revealed]').count()==9,'Reveal second letter')
        need(loc('#statement tbody tr').count()==13 and loc('#statement tr.known').count()==9 and
             loc('#statement tr.flipped').count()==2,'Shared replies and two differences')
        need(page.evaluate('document.documentElement.scrollWidth<=innerWidth+1'),'Wide reply')
        case=json.loads(download('#download-pair','thirteen.json'))
        need(case['status'].startswith('Synthetic') and case['model']['row_totals']==[19,28] and
             case['first']=={'F':[0,3],'G':[0,3]} and len(case['second'])==7 and
             case['stamps_used']==9 and case['sufficient_followup_for_first_answers']==list('ABHIJKLM'),
             'Thirteen-column export')
        asked=case['first']|case['second']
        need(not set(asked).intersection(case['home_transfer']) and
             [row['pass'] for row in case['ledgers']]==[True,False],'Hidden swap')
        for row in case['ledgers']:
            for column,reply in asked.items():
                i=ord(column)-65
                need([row['home'][i],row['abroad'][i]]==reply,'Different transcript')
        replay=loc('#repeat-letter').get_attribute('href')
        need('first=' not in replay and 'last=' not in replay and 'units=3' in replay and
             'letter=ABCDEHI' in replay and replay.endswith('sent=1#thirteen') and
             case['replay'].startswith('https://velvet8418.github.io/what-follows/six.html?') and
             urlsplit(replay).query==urlsplit(case['replay']).query,'Isolated replay link')
        click('#volumes [data-unit="2"]')
        need(loc('#statement tr.known').count()==9 and 'units=2' in loc('#repeat-letter').get_attribute('href'),
             'Switch books and keep both lists')
        click('#rewrite')
        click('#clear-letter')
        click('#post-letter')
        need(loc('#statement tr.known').count()==2 and 'letter=&' in loc('#repeat-letter').get_attribute('href'),
             'Blank second letter')
        before=loc('html').get_attribute('lang')
        click('#lang')
        check_language_switch(page, before)
        need(loc('#statement tr.known').count()==2 and loc('#volumes [data-unit="2"][aria-pressed=true]').count()==1
             and loc('#columns [data-state=revealed]').count()==1,'Keep both games across languages')
        click('#send')
        need('units=' not in loc('#share').get_attribute('href') and
             'letter=' not in loc('#share').get_attribute('href'),'Isolated ten-column replay')
        page.goto(replay.replace('letter=ABCDEHI','letter=AEF'))
        need(loc('#receipt').is_hidden() and loc('#parcels button:enabled').count()==11,
             'Reject a repeated first-round column')
        page.goto(replay)
        need(loc('#receipt').is_visible() and loc('#statement tr.known').count()==9 and
             loc('#volumes [data-unit="3"][aria-pressed=true]').count()==1 and
             loc('#columns [data-state=revealed]').count()==0,'Replay the thirteen-column letter')
        click('#ten-plan summary')
        need(loc('#ten-plan p').first.is_visible(),'Ten-stamp upper bound')
    elif name=='field':
        for mode,n in [('rail',5),('land',12),('city',12),('all',29)]:
            click(f'[data-cat={mode}]')
            need(loc('#gallery button').count()==n,'Photo filter')
        click('[data-pos="100"]')
        need(loc('#compare-range').input_value()=='100','Comparison slider')
        click('#gallery button')
        page.keyboard.press('ArrowLeft')
        need('29 / 29' in text('#count'),'Last photo')
        page.keyboard.press('ArrowRight')
        need('1 / 29' in text('#count'),'First photo')
        page.keyboard.press('Escape')
        # WebKit can dispatch the native dialog cancellation after keyup.
        loc('#view').wait_for(state='hidden',timeout=5000)
        need(loc('#view').get_attribute('open') is None,'Close image')
        need(page.evaluate('''async()=>{const images=[...document.querySelectorAll('#gallery img')];
             for(const i of images){
               i.loading='eager';
               try { await i.decode() }
               catch (e) { throw new Error('Cannot decode '+i.getAttribute('src')+' ('+e.name+')') }
             }
             return images.every(i=>i.naturalWidth===Number(i.getAttribute('width')))}'''),'Image dimensions')
    elif name=='library':
        need(loc('#bookmarks button').count()==20,'Notes')
        click('[data-id=F02]')
        need('github.com' in loc('#source').get_attribute('href'),'Prior proof link')
        click('#nextnote')
        need('F03' in text('#cat'),'Next note')
        need(loc('#claimlist button').count()==12,'Claim register size')
        for code in ('T1','T2','T3','D1','D2','D3','F1','F2','F3','Q1','Q2','Q3'):
            click('[data-claim='+code+']')
            need(text('#tag').startswith(code) and loc('#argument p').count()==5,'Claim text')
            need(loc('#citations p').count()>0 and loc('#claimfiles a').count()>0,'Missing claim references')
        claim=json.loads(download('#saveclaim','claim.json'))
        need(claim['claim']['id']=='Q3' and claim['sources'][0]['id']=='X03','Claim export')
        click('[data-claim=T3]')
        click('#sources summary')
        click('#citations p a:last-child')
        need(text('#cat').startswith('T01'),'Read cited passage')
        click('#counts [data-track=tourism][data-lens=aggregation]')
        need('19' in text('#count'),'Cross filter')
        click('#next')
        need(loc('#results li').count()==7,'Page size')
        click('#finder [type=reset]')
        loc('#search').fill('W1975110985')
        need(loc('#results .warn').count()==1,'Known mismatch')
        loc('#search').fill('https://doi.org/10.5281/zenodo.24767332')
        need(loc('#results .warn').count()==1,'Removal notice')
        data=json.loads(download('#save','evidence.json'))
        need(len(data['records'])==1 and data['records'][0]['id']=='W7242395652','Literature download')
        loc('#search').fill('zzzzzzzzzzzzzzzzzzzzz')
        need(loc('#save').is_disabled(),'Empty result')
    elif name=='review':
        def blind():
            return page.evaluate('''() => !window.READINGS && !window.LIBRARY &&
                !document.querySelector('script[src*="readings"]') &&
                !JSON.stringify(window.TITLES).includes('"label":')''')
        def restore(obj):
            loc('#file').set_input_files(dict(name='progress.json',mimeType='application/json',
                                               buffer=json.dumps(obj).encode('utf8')))
        need(blind() and loc('#indexing button').count()==25,'Unmarked cards')
        click('[data-topic=method]')
        click('[data-topic=fairness]')
        click('[data-topic=disclosure]')
        click('#marks label:first-of-type')
        loc('#why').fill('First short note.')
        click('#next')
        click('#marks label:nth-of-type(2)')
        loc('#why').fill('A possible second meaning.')
        answers=json.loads(download('#save','review.json'))
        need(answers['track']=='disclosure' and answers['rows'][1]['label']=='unclear' and
             not answers['revealed'] and not loc('#reveal').is_visible(), 'Saved one track')
        click('[data-topic=tourism]')
        need(not loc('#why').input_value(), 'Track separation')
        restore({**answers,'snapshot':'obsolete'})
        page.wait_for_function('document.querySelector("#message").textContent.length>0')
        need(not loc('#confirm').is_visible(), 'Reject obsolete worksheet')
        restore(answers)
        click('#cancel')
        need('tourism' in page.url,'Cancel restore')
        restore(answers)
        click('#yes')
        need(loc('#why').input_value()=='A possible second meaning.', 'Restore note')
        click('#empty')
        need('03 / 25' in text('#leaf'),'Skip answered cards')
        for i,row in enumerate(answers['rows']):
            row.update(label='direct',note=f'Example note {i}')
        answers['rows'][-1]['note']=''
        restore(answers)
        click('#yes')
        click('#empty')
        need(blind() and '25 / 25' in text('#leaf') and not loc('#reveal').is_visible(), 'Wait for reasons')
        loc('#why').fill('Example note 24')
        need(blind(),'Labels loaded before deliberate reveal')
        click('#reveal')
        loc('#result').wait_for()
        need(loc('#different button').count()==5, f'Disagreement count {text("#summary")}')
        need(loc('#marks input').first.is_disabled() and not loc('#why').is_editable(), 'Lock readings')
        click('#different button')
        need(bool(text('#after b')),'Read initial reason')
        data=json.loads(download('#save-diff','comparison.json'))
        need(len(data['comparison'])==25 and data['comparison'][12]['project']=='mismatch','Full comparison')
        review=json.loads(download('#save','frozen.json'))
        need(review['revealed'] and review['rows'][-1]['note']=='Example note 24','Locked review')
        page.reload()
        loc('#result').wait_for()
        click('#reset')
        click('#yes')
        need(not loc('#result').is_visible() and not loc('#why').input_value(),'Clear topic')
    elif name=='fairness':
        need(loc('#outcome.fails').count()==1 and loc('#words-list button').count()==24,'Borda')
        click('.presets [data-word=ABCCBA]')
        need(loc('#outcome.passes').count()==1,'Snake')
        click('[data-mode="1"]')
        click('.presets [data-word=ABBCCA]')
        need(loc('#words-list button').count()==6 and loc('#outcome.passes').count()==1,'Different scales')
        click('#turns button')
        need(loc('#outcome.fails').count()==1, 'Change turn')
        for value,n in [('0',24),('1',16),('10',16),('20',10),('30',8)]:
            click('[data-plus="'+value+'"]')
            need(int(text('#survivors'))==n and loc('#bonusorders .stable').count()==n,'Bonus threshold')
        click('[data-order=ABCCAB]')
        need('×' in text('#margin'),'Small bonus failure')
        click('[data-order=BACCAB]') if loc('[data-order=BACCAB]').count() else click('#bonusorders .stable')
        need('✓' in text('#margin'),'B moves first')
    elif name=='disclosure':
        for k,x in [('increase','36,250'),('decrease','34,000'),('unchanged','36,000')]:
            click('[data-world='+k+']')
            need(text('#accounts .target')==x, 'Sales example')
            click('[data-year="2024"]')
            need(text('#accounts .target')=='36,000','Baseline')
        click('.quotation summary')
        need('lower net sales of iPhone' in text('blockquote'),'Quotation')
    elif name=='hotel':
        click('[data-guess=unsure]')
        need(loc('#dispatch').is_visible() and '2021' in text('#dispatch'),'Clipping')
        click('#again')
        need(loc('#dispatch').is_hidden(),'Back to the street')
        click('[data-guess=yes]')
        click('#dispatch .goldbtn')
        for table in ('#bridge','#deduct','#us-grid'):
            need(loc(table).evaluate('e=>e.getBoundingClientRect().right<=e.parentElement.getBoundingClientRect().right+1'),
                 'Financial table wider than its paper '+table)
        for model,count,valid in [(0,540,[13,28,8]),(1,27,[13,17,19]),(2,1,[0,30,19])]:
            click(f'[data-model="{model}"]')
            need(text('#possible')==str(count) and loc('.pane:not(.out)').count()==count,'Lit windows')
            need(loc('#franchise').is_disabled()==(model==2) and loc('#incentive').is_disabled()==(model>0),'Control locks')
            need(loc('#deduct tbody td:nth-child(3)').all_text_contents()==list(map(str,valid)),'Example eliminations')
        ex=json.loads(download('#save-case','hotel.json'))
        need(ex['model_count']==1 and ex['displayed']['elimination']==[0,30,19]
             and ex['all_possible_changes_from_2024_by_row']==[[0,0],[0,0],[19,19]],'Hotel export')
        click('[data-model="0"]')
        press_button(loc('#building .pane').last)
        need(text('#val-i')=='19' and text('#val-f')=='26','Last window')
        loc('#incentive').press('Home')
        need(text('#val-i')=='0','Window keyboard')
        for mode,val in [('increase','2,100'),('decrease','1,900'),('tie','2,000')]:
            click('[data-us='+mode+']')
            need(val in text('#us-grid .marked td'),'Region allocation')
        need(loc('#negatives button').count()==6,'Chicago photographs')
        click('#prev-print')
        need('2024' in text('#print-place'),'Last print')
        loc('#prev-print').press('ArrowRight')
        need('2010' in text('#print-place') and 'Daniel Schwen' in text('#print-author'),'Photo credit')
    elif name=='rounds':
        need(loc('#matrix button').count()==5 and loc('#matrix b').count()==25,'Cost chart')
        need(loc('#summary tbody tr').count()==5 and '206,032' in text('#bookname'),'Book counts')
        for i in [6,7,8,9]:
            click(f'#matrix [data-n="{i}"]')
            need(loc('#months button').count()==i, 'Switch month count')
        for i in [6,7]:
            click(f'#months [data-i="{i}"]')
        click('#post')
        need('G=' in text('#live') and 'H=' in text('#live'),'Pair reply')
        for i in range(5):
            click(f'#months [data-i="{i}"]')
        click('#post')
        need(loc('#slips article').count()==2 and loc('#slips .asked').count()==56,'Two witnesses')
        data=json.loads(download('#save','rounds.json'))
        yes,no=data['completions']
        need(yes['pass'] and not no['pass'] and data['remaining']==dict(stamps=0,letters=4),'Exported verdicts')
        for group in data['replies']:
            for label,amount in group.items():
                i=ord(label)-65
                need(yes['home'][i]==no['home'][i]==amount,'Reply changed')
        url=loc('#share').get_attribute('href')
        need('mail=GH-ABCDE' in url,'Share both letters')
        click('#back')
        need(loc('#slips article').count()==0 and loc('#months .known').count()==2,'Undo letter')
        page.goto(url.replace('GH-ABCDE','GH-G'))
        need(loc('#months .known').count()==0,'Reject repeated queries')
        page.goto(url)
        need(loc('#slips .miss').count()==1,'Restore position')
        click('#matrix [data-n="5"]')
        for i in [0,1]:
            click(f'#months [data-i="{i}"]')
            click('#post')
        need(loc('#slips .pass').count()==1,'Fifth month witness')
        click('#long')
        for _ in range(3):
            click('#post')
        need(loc('#slips .pass').count()==1 and loc('#slips .miss').count()==0,'Positive strategy path')
        click('#no')
        for _ in range(3):
            click('#post')
        need(loc('#slips .miss').count()==1,'Negative strategy path')
        click('#yes')
        loc('#serial').fill('48')
        click('#open button')
        click('#post')
        before=loc('html').get_attribute('lang')
        click('#lang')
        check_language_switch(page,before)
        need(loc('#serial').input_value()=='48' and loc('#months .known').count()==1,'Restore numbered ledger')
        click('#reset')
        need(loc('#months .known').count()==0,'Restart')
    elif name=='inn':
        def totals():
            return [int(v) for v in loc('#slips tbody td:last-child').all_text_contents()]
        def lights():
            return tuple(loc('.night').nth(i).locator('.window.on').count() for i in range(4))
        need(loc('#print').evaluate('e => e.naturalWidth > 0'), 'Inn illustration')
        click('#cat')
        need(loc('#whiskers').is_visible(), 'Doorway hint')
        page.keyboard.press('Escape')
        need(loc('#whiskers').is_hidden(), 'Dismiss hint')
        click('#enter')
        need(totals()==[7,7] and lights()==(3,1,3,3), 'Arrival')
        sat=loc('.night').nth(1).locator('button')
        sat.last.press('Enter')
        need(totals()==[8,8] and sat.last.is_disabled(), 'Shared Saturday')
        click('#third')
        need(totals()==[8,8,9] and loc('#third-act').is_visible(), 'Unfold C')
        for pair, matched in enumerate(((0,1),(0,2),(1,2))):
            click(f'[data-pair="{pair}"]')
            need(tuple(j for j,v in enumerate(totals()) if v==8)==matched,'Pair switch')
        click('#why summary')
        need('96' in text('#count') and '3 / 3 / 3' in text('#count'), 'Count 96 books')
        click('#spare')
        need('144' in text('#count') and '6 / 6 / 6' in text('#count'), 'Count 144 books')
        click('#solution')
        need(lights()==(3,3,2,3) and totals()==[8]*3, 'Unique repair')
        url=loc('#share').get_attribute('href')
        need('book=3323' in url and 'sat=3' in url and 'slips=3' in url, 'Inn link')
        # Reject an invalid book first. The valid URL must then load another
        # document even if the initial address update has already taken place.
        page.goto(url.replace('book=3323','book=4444'))
        need(lights()==(3,1,3,3), 'Out-of-range link')
        page.goto(url)
        need(totals()==[8]*3 and loc('#spare').is_checked(), 'Restore joint ledger')
        click('#spare')
        need(lights()==(3,2,2,3) and totals()==[7,7,8], 'Restore Saturday limit')
        click('#third')
        need(len(totals())==2 and loc('#third-act').is_hidden(), 'Fold C')
        click('#example')
        need(totals()==[8,8], 'Pair example')
        click('#reset')
        need(totals()==[7,7] and lights()==(3,1,3,3), 'Reset inn')
        click('#third')
        click('#spare')
        need(loc('#solution').is_visible() and totals()==[7,7,9], 'Prepare rapid edits')
        # Exercise rapid edits and change language before the address bar catches up.
        before=loc('html').get_attribute('lang')
        page.evaluate("""() => {
            const [minus,plus] = document.querySelectorAll('.night:first-child button');
            for (let i=0;i<120;i++) { plus.click(); minus.click() }
            document.querySelector('#solution').click();
            document.querySelector('#lang').click();
        }""")
        check_language_switch(page, before)
        need(lights()==(3,3,2,3) and totals()==[8]*3 and loc('#spare').is_checked(),
             'Language switch lost the latest ledger')
    elif name=='community':
        need(loc('#proofs a[href*="inn.html"]').count()==2 and
             loc('#proofs a[href$="PROOFS.md"]').count()==1 and
             loc('#proofs a[href="https://github.com/VelVet8418/what-follows/issues/9"]').count()==1,
             'Proof relay links')
        need(loc('#stops button').count()==5,'Tasks')
        for code in ('Q01','F01','D01','L01','T01'):
            click('[data-ticket='+code+']')
            need(code in text('#code') and code in loc('#share-pass').get_attribute('href'),'Ticket')
            num=('T01','Q01','F01','D01','L01').index(code)+1
            need(loc('#work').get_attribute('href')=='https://github.com/VelVet8418/what-follows/issues/'+str(num),'Issue link')
        need('T01' in download('#save-pass','task.md'),'Ticket download')
        loc('#memo').fill('A trial observation')
        click('#copymemo')
        page.wait_for_function("document.querySelector('#status').textContent.length > 0")
    elif name.startswith('read'):
        need(loc('#data tbody tr').count()==13 and '444,079' in text('.equation'),'Static proof')


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('--base', help='test an existing deployment instead of loopback')
    p.add_argument('--engine', choices=['chromium','firefox','webkit'],default='chromium')
    p.add_argument('--sizes', nargs='+',default=['1440:920:zh','390:844:en'])
    p.add_argument('--pages',nargs='+',choices=PAGES,default=PAGES)
    p.add_argument('--layout-only',action='store_true')
    p.add_argument('--motion',action='store_true',help='play the opening ride')
    args=p.parse_args()
    with sync_playwright() as api,server(args.base) as base, TemporaryDirectory() as tmp:
        browser=getattr(api,args.engine).launch(headless=True,timeout=120000)
        for size in args.sizes:
            w,h,lang=size.split(':')
            for name in args.pages:
                page=browser.new_page(viewport={'width':int(w),'height':int(h)},
                                      reduced_motion='no-preference' if args.motion else 'reduce')
                page.set_default_timeout(60000)
                errors=[]
                page.on('pageerror',lambda e:errors.append(str(e)))
                page.on('response',lambda r:errors.append((r.status,r.url)) if r.status>=400 else None)
                failed=[]
                page.on('requestfailed',lambda r:failed.append((r.resource_type,Path(urlsplit(r.url).path).name,r.failure)))
                page.goto(base+name+'.html?lang='+lang,wait_until='load',timeout=150000)
                need(not errors and not any(t=='script' for t,_,_ in failed),
                     f'{name} load errors {errors} {failed}')
                inspect(page,name,int(w),lang)
                if not args.layout_only:
                    interactions(page,name,Path(tmp))
                    if name=='index':
                        before=page.locator('html').get_attribute('lang')
                        page.locator('#lang').click()
                        check_language_switch(page, before)
                need(not errors, f'{name} {errors}')
                page.close()
                print(f'OK  {args.engine}  {size}  {name}',flush=True)
        if 'read' in args.pages:
            page=browser.new_page(java_script_enabled=False)
            for name in ('read','read-en'):
                page.goto(base+name+'.html',wait_until='networkidle',timeout=120000)
                need('444,079' in page.locator('.equation').inner_text(),'No-script text')
            page.close()
            print('OK  both text editions without JavaScript')
        browser.close()


if __name__=='__main__':
    main()
