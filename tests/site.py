"""Offline structural checks. For interactive smoke tests see browser.py."""
from collections import Counter
from html.parser import HTMLParser
import csv
import hashlib
import json
from pathlib import Path
import re
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]
WEB = ROOT/'docs'
GITHUB = 'https://github.com/VelVet8418/what-follows/'


def check(ok, what):
    if not ok:
        raise AssertionError(what)


class Page(HTMLParser):
    def __init__(self, file):
        super().__init__()
        self.file, self.links, self.ids = file, [], set()
        self.feed(file.read_text(encoding='utf8'))
        self.close()

    def handle_starttag(self, tag, attrs):
        d = dict(attrs)
        if 'id' in d:
            check(d['id'] not in self.ids, f'Duplicate id in {self.file.name}: {d["id"]}')
            self.ids.add(d['id'])
        if tag == 'img':
            check('alt' in d, f'Image without alt in {self.file.name}')
        if tag in ('img', 'script') and d.get('src'):
            check(not urlsplit(d['src']).netloc, 'Unexpected third-party asset')
        for name in ('src','href'):
            if d.get(name):
                self.links.append(d[name])


def verify_links(file, links, pages):
    for raw in links:
        url = urlsplit(raw)
        if raw.startswith(GITHUB):
            path = raw[len(GITHUB):].split('#')[0].split('?')[0]
            if path.startswith(('blob/main/','tree/main/')):
                local = ROOT/unquote(path[10:])
                check(local.exists(), f'Broken source link in {file.name} → {path}')
        if url.scheme or url.netloc:
            check(url.scheme in ('https','http'),f'Unexpected link scheme {raw}')
            continue
        dest = (file.parent/unquote(url.path)).resolve() if url.path else file
        check(dest.is_relative_to(WEB) and dest.is_file(),f'Broken link in {file.name} → {raw}')
        if url.fragment and dest in pages:
            check(unquote(url.fragment) in pages[dest].ids, f'Missing section in {file.name} → {raw}')


def main():
    check((WEB/'.nojekyll').exists(), 'Serve static files verbatim')
    pages = {f:Page(f) for f in WEB.glob('*.html')}
    check(WEB/'inn.html' in pages and (ROOT/'PROOFS.md').is_file(), 'Missing proof relay')
    inn = (WEB/'inn.html').read_text(encoding='utf8')
    for item in ('原创插画','Original illustration','虚构','Fictional','PROOFS.md','inn.js','inn.css'):
        check(item in inn, 'Inn labels or links: ' + item)
    for image in ('inn.webp','inn-small.webp'):
        illustration = WEB/'assets'/'illustrations'/image
        check(image in inn and illustration.read_bytes()[8:12]==b'WEBP',image)
    for name in ('index.html','community.html'):
        check('inn.html' in pages[WEB/name].links, 'Missing inn entrance in ' + name)
    mail=pages[WEB/'six.html']
    for name in ('index','community','six'):
        check('rounds.html' in pages[WEB/(name+'.html')].links,'Missing round game link in '+name)
    rounds=pages[WEB/'rounds.html']
    check({'play','proof','challenge','matrix','months','slips'}<=rounds.ids and
          {'rounds.css','rounds-core.js','rounds.js','rounds-data.js','rounds.csv'}<=set(rounds.links),
          'Missing round game or source')
    check({'thirteen','parcels','receipt','ten-plan'}<=mail.ids and
          {'#thirteen','thirteen.js','nightmail.js',GITHUB+'blob/main/tests/thirteen.js'}<=set(mail.links),
          'Missing thirteen-column game, proof plan or test')
    for name,page in pages.items():
        verify_links(name,page.links,pages)
    for file in WEB.glob('*.css'):
        links = re.findall(r'url\(\s*["\x27]?([^"\x27)\s]+)',file.read_text(encoding='utf8'))
        verify_links(file,links,pages)
    for f in WEB.glob('*.js'):
        links = re.findall(r"""["']([a-z-]+\.html(?:[?#][\w?=&-]+)?)["']""",f.read_text(encoding='utf8'))
        verify_links(f,links,pages)
    for f in ROOT.rglob('*.md'):
        if any(folder in f.parts for folder in ('.git','scratch','.venv','.lake','node_modules')):
            continue
        src = f.read_text(encoding='utf8')
        for ref in re.findall(r'\[[^\]\n]*\]\(([^)\s]+)\)', src):
            u = urlsplit(ref)
            if u.scheme or u.netloc or not u.path:
                continue
            target = (f.parent/unquote(u.path)).resolve()
            check(target.is_relative_to(ROOT) and target.exists(),f'Broken local reference in {f.name} → {ref}')
    papers = ('aggregate-peaks','fair-drafts','adaptive-questions','sharp-queries','seasonal-evidence')
    for name in papers:
        data=(WEB/'assets'/(name+'.pdf')).read_bytes()
        check(data.startswith(b'%PDF-') and data.rstrip().endswith(b'%%EOF'), 'Incomplete PDF '+name)
    directory=WEB/'photos'
    photos = json.loads((directory/'catalog.json').read_bytes())
    register = (directory/'README.md').read_text(encoding='utf8')
    check(Counter(p['category'] for p in photos)=={'land':12,'city':12,'rail':5},'Photo count')
    check(set(f.name for f in directory.glob('*.webp'))=={r['file'] for r in photos},'Unregistered photograph')
    for p in photos:
        for f in ('author','date','place','url','image_url','license','license_url','changes','zh','en'):
            check(p[f].strip(),f'Missing {f} for {p["file"]}')
        check(all(p[f] in register for f in ('url','image_url','license_url','file')),p['file'])
        check((directory/p['file']).read_bytes()[8:12]==b'WEBP',p['file'])
    with (directory/'audit/photo-audit.csv').open(encoding='utf8',newline='') as src:
        audit=list(csv.DictReader(src))
    check(len(audit)==len(photos),'Missing provenance checks')
    for row,p in zip(audit,photos):
        for key,field in [('webp','file'),('source_url','url'),('licence_url','license_url'),
                          ('capture_date','date'),('source_title','title'),('place','place')]:
            check(row[key]==p[field],f"Photo record {key} differs in {p['file']}")
        digest=hashlib.sha256((directory/p['file']).read_bytes()).hexdigest()
        check(row['webp_sha256']==digest,'Review the image '+p['file'])
    check('https://[' not in register,'Formatting of photo attribution')
    count=len(photos)
    for subdir,size in (('tirol',8),('chicago',6),('durbuy',6)):
        place=directory/subdir
        records=json.loads((place/'catalog.json').read_bytes())
        with (place/'photo-audit.csv').open(encoding='utf8',newline='') as src:
            audit=list(csv.DictReader(src))
        register=(place/'README.md').read_text(encoding='utf8')
        check(len(records)==len(audit)==size, subdir+' photo count')
        check({f.name for f in place.glob('*.webp')} == {p['file'] for p in records},subdir+' file register')
        for row,p in zip(audit,records):
            for key,field in [('webp','file'),('source_url','url'),('licence_url','license_url'),
                              ('capture_date','date'),('source_title','title'),('place','place'),
                              ('credit','author'),('licence','license')]:
                check(row[key]==p[field] and p[field] in register, f'{subdir} attribution {key} in {p["file"]}')
            content=(place/p['file']).read_bytes()
            check(p['image_url'] in register and content[8:12]==b'WEBP', p['file'])
            check(hashlib.sha256(content).hexdigest()==row['webp_sha256'], subdir+' photograph '+p['file'])
        count+=len(records)
    check(count==len(list(directory.rglob('*.webp'))),'Unregistered field photograph')
    text = (WEB/'read-en.html').read_text(encoding='utf8')
    check('<script' not in text and '?lang=en?' not in text,'Unexpected English script or language suffix')
    for f in ['Saarland.lean','adaptivity/Bound.lean','adaptivity/Sharpness.lean']:
        check('#print axioms' in (ROOT/'tourism'/f).read_text(encoding='utf8'),f)
    print(f'{len(pages)} HTML pages, local links, styles, {len(papers)} PDFs and {count} photo credits checked.')


if __name__ == '__main__':
    main()
