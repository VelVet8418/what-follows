"""Optional Playwright checks. Run without flags against a temporary loopback server."""
from argparse import ArgumentParser
from contextlib import contextmanager
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import threading
from playwright.sync_api import sync_playwright

SITE = Path(__file__).resolve().parents[1]/'docs'
PAGES = ('index','questions','atlas','windows','field','library','fairness','disclosure','community','read','read-en')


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


def interactions(page, name, tmp):
    loc=page.locator
    def click(q):
        loc(q).first.click()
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
            loc('#doors button').nth(i).click()
            click('#clue button')
            if i==6:
                need(loc('#bound').get_attribute('open') is not None and '76,707' in text('#clue'),'July proof')
            else:
                need(loc('#clue tr').count()==14,'Missing alternative')
        need(loc('#cases tr').count()==6,'EU screen')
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
        loc('#months button').nth(6).click()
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
            loc('#columns button').nth(index).click()
        need(loc('#compare table').count()==1,'No optimum completion')
        click('#undo')
        click('#reset')
        loc('#reply').select_option('manual')
        click('#columns button')
        loc('#branch button').nth(1).click()
        need(loc('#hint').is_disabled(),'A=1 should decide')
        click('[data-play=fixed]')
        for i in range(4):
            loc('#columns button').nth(i).click()
        click('#inspect')
        need(loc('#compare table').count()==2,'No fixed-list counterexample')
        loc('#columns button').nth(4).click()
        click('#inspect')
        need('334' in text('#state') and loc('#compare table').count()==0,'Fixed five should pass')
        click('[data-play=cert]')
        for i in [0,4]:
            loc('#columns button').nth(i).click()
        click('#inspect')
        need(loc('#compare table').count()==0,'Positive pair failed')
        for i in range(4):
            click('#witness')
        need(page.evaluate("fixedOrders[0].length===5 && opt.d===3 && tableaux.length===334"), 'Exhaustive query costs')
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
        need(not loc('#view').is_visible(),'Close image')
        need(page.evaluate('''async()=>{const images=[...document.querySelectorAll('#gallery img')];
             for(const i of images){i.loading='eager';await i.decode()}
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
    elif name=='community':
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
                page.goto(base+name+'.html?lang='+lang,wait_until='load',timeout=150000)
                inspect(page,name,int(w),lang)
                if not args.layout_only:
                    interactions(page,name,Path(tmp))
                    if name=='index':
                        click=page.locator('#lang')
                        click.click()
                        expected='en' if lang=='zh' else 'zh-CN'
                        page.wait_for_function("v=>document.documentElement.lang===v",arg=expected)
                need(not errors, f'{name} {errors}')
                page.close()
                print(f'OK  {args.engine}  {size}  {name}',flush=True)
        if 'read' in args.pages:
            page=browser.new_page(java_script_enabled=False)
            for name in ('read','read-en'):
                page.goto(base+name+'.html',timeout=120000)
                need('444,079' in page.locator('.equation').inner_text(),'No-script text')
            page.close()
            print('OK  both text editions without JavaScript')
        browser.close()


if __name__=='__main__':
    main()
