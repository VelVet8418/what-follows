"""Bind the public story to verified snapshots. Run at the repository root."""
from pathlib import Path
from itertools import product
import sys
import re
import csv
import json
from dataclasses import asdict

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT/'fairness'))
from tourism.one_cell import audit
from tourism.series import scan, read, series
from tourism.sensitivity.check import MEASURES, changes
from rank_drafts import classify
from evidence.audit.compare import edition

OUT = ROOT/'docs'/'assets'


def emit(dest, name, val, check):
    data = json.dumps(val, separators=(',', ':'), ensure_ascii=False)
    text = f"window.{name}={data};\n"
    if check:
        if dest.read_text(encoding='utf8') != text:
            raise SystemExit(f"Stale web asset: {dest.name}")
    else:
        dest.write_text(text, encoding='utf8', newline='\n')


def atlas():
    """Preserve the six monthly rows and signs for every point, including near ties."""
    db, names = read()
    years = {}
    pairs = []
    counts = {k: [0, 0, 0, 0] for k in MEASURES}
    for geo, _, year, tables in series(db, names, 'origin'):
        delta = []
        for rule in MEASURES:
            a,b,c = changes(tables,year,rule)
            nums = [round(float(v * 100),10) for v in (a,b,c)]
            if any((n > 0)-(n < 0) != (v > 0)-(v < 0) for n,v in zip(nums,(a,b,c))):
                raise ValueError('A direction was lost in rounding')
            delta.append(nums)
            counts[rule][0] += 1
            counts[rule][1] += int(a < 0)
            counts[rule][2] += int(a < 0 < max(b,c))
            counts[rule][3] += int(a < 0 < min(b,c))
        place = years.setdefault(geo, {'name':names[geo], 'nights':{}})
        for t, table in enumerate(tables):
            place['nights'][year+t] = table[1:]
        pairs.append([geo,year,delta])
    with (ROOT/'tourism/sensitivity/summary.csv').open(encoding='utf8',newline='') as f:
        ref = {r['rule']:[int(r[k]) for k in ('pairs','total_down','some_up_given_down','both_up_given_down')] for r in csv.DictReader(f)}
    if counts != {k:ref[k] for k in counts}:
        raise ValueError('Unexpected atlas totals')
    return {'rules': MEASURES, 'places': years, 'pairs': pairs}


def text_edition(check):
    """A second, English-only HTML file also works without JavaScript."""
    src = (OUT.parent/'read.html').read_text(encoding='utf8')
    src = src.replace('lang="zh-CN"', 'lang="en"')
    src = re.sub(r'<script[^>]*></script>', '', src)
    src = re.sub(r'<header id="masthead"></header>', '', src)
    src = re.sub(r'<footer id="credits"></footer>', '', src)
    src = re.sub(r'<noscript>.*?</noscript>', '<div class="edition"><a href="index.html">What Follows?</a><a href="read.html">中文</a></div>', src)
    src = re.sub(r' data-en="([^"]*)">[^<]*<', r'>\1<', src)
    src = re.sub(r' (alt|aria-label)="[^"]*" data-en-(?:alt|label)="([^"]*)"', r' \1="\2"', src)
    src = re.sub(r'<meta name="description"[^>]+>', '<meta name="description" content="Published guest-nights in Saarland and the limits of inference from aggregate numbers.">', src)
    src = re.sub(r'href="(index|community|atlas|field)\.html', r'href="\1.html?lang=en', src)
    if 'data-en' in src or '<script' in src:
        raise ValueError('Unexpected markup in the text edition')
    dest = OUT.parent/'read-en.html'
    if check:
        if dest.read_text(encoding='utf8') != src:
            raise SystemExit('Stale English text edition')
    else:
        dest.write_text(src,encoding='utf8',newline='\n')


def portfolio(atlas_data):
    """Use the starting year for public links. The research CSV uses the ending year."""
    def mask(s):
        return sum(1 << (int(i)-1) for i in s.split())
    data = {}
    with (ROOT/'tourism/portfolio/portfolio.csv').open(encoding='utf8',newline='') as file:
        for row in csv.DictReader(file):
            key=row['geo']+'-'+str(int(row['year'])-1)
            if key in data:
                raise ValueError('Duplicate pair '+key)
            data[key]={k:int(row[k]) for k in ['dom_up','for_up','C','shortest','joint','F']}
            data[key]['single']=int(row['single_no']) if row['single_no'] else None
            data[key]['example']=mask(row['example'])
            data[key]['omit']=mask(row['omit'])
    if set(data)!={f'{g}-{y}' for g,y,_ in atlas_data['pairs']} or len(data)!=1136:
        raise ValueError('Incompatible cohorts')
    return {'records':data,'photos':json.loads((ROOT/'docs/photos/durbuy/catalog.json').read_bytes())}


def main(check):
    text_edition(check)
    report = audit()
    atlas_data=atlas()
    emit(OUT/'atlas.js', 'ATLAS', atlas_data, check)
    emit(OUT/'portfolio.js', 'PORTFOLIO', portfolio(atlas_data), check)
    screen = scan()
    for name, d in [('saarland', report), ('screen', screen)]:
        same = json.load((ROOT/'tourism'/f'{name}.json').open(encoding='utf8'))
        if json.dumps(same, sort_keys=True) != json.dumps(d, sort_keys=True):
            raise ValueError(f"Snapshot differs: {name}")
    emit(OUT/'reports.js', 'REPORT', [report, screen['origin']], check)
    emit(OUT/'apple.js', 'APPLE', json.loads((ROOT/'disclosure/apple.json').read_text(encoding='utf8')), check)
    hotel = json.loads((ROOT/'disclosure/hotel/hilton.json').read_bytes())
    hotel['photos'] = json.loads((ROOT/'docs/photos/chicago/catalog.json').read_bytes())
    emit(OUT/'hotel.js', 'HOTEL', hotel, check)
    catalog = json.loads((ROOT/'docs/photos/catalog.json').read_text(encoding='utf8'))
    if len(catalog) != len({item['file'] for item in catalog}):
        raise ValueError('Duplicate photo')
    for row in catalog:
        if not (ROOT/'docs/photos'/row['file']).is_file() or not row['url'].startswith('https://'):
            raise ValueError(row['file'])
    emit(OUT/'photos.js', 'PHOTOS', catalog, check)
    tirol = json.loads((ROOT/'docs/photos/tirol/catalog.json').read_bytes())
    emit(OUT/'tirol.js', 'TIROL', tirol, check)
    # A contact sheet in reading order. A photograph appears once even
    # if it also opens a chapter. Keep only the display and credit fields.
    journey = []
    keys = ('date', 'author', 'url', 'license', 'license_url', 'changes', 'zh', 'en')
    for prefix, items, first in [
        ('', catalog, 'city-markt-night.webp'),
        ('tirol/', tirol, 'tirol-kirchberg-winter.webp'),
        ('durbuy/', json.loads((ROOT/'docs/photos/durbuy/catalog.json').read_bytes()), 'durbuy-ourthe.webp'),
        ('chicago/', hotel['photos'], 'hilton-chicago-night.webp')]:
        start = next(i for i,pic in enumerate(items) if pic['file']==first)
        journey.append([dict({k:pic[k] for k in keys}, file=prefix+pic['file'])
                        for pic in items[start:]+items[:start]])
    emit(OUT/'journey.js', 'JOURNEY', journey, check)
    archive = {k:json.loads((ROOT/'evidence'/(k+'.json')).read_bytes()) for k in ('review','summary','works')}
    watch = {'W7242395652':'The source record was removed. Do not use the indexed OA flag as evidence of access.'}
    archive['warnings'] = watch
    cards, key = edition()
    emit(OUT/'titles.js', 'TITLES', cards, check)
    emit(OUT/'readings.js', 'READINGS', key, check)
    archive['sample'] = {i: row['label'] for i, row in key['labels'].items()}
    for item in ('claims','references'):
        archive[item] = json.loads((ROOT/'evidence/claims'/(item+'.json')).read_bytes())
    emit(OUT/'papers.js', 'LIBRARY', archive, check)
    scores = [(6, 5, 4, 3, 2, 1)]*3
    unusual = [(100, 64, 40, 30, 20, 10)]*2 + [(10, 9, 8, 7, 6, 5)]
    result = []
    for rows, expected in ((scores, 24), (unusual, 6)):
        words = {}
        for w in product((1,2,3), repeat=6):
            code = ''.join('ABC'[i-1] for i in w)
            outcome = classify(w, rows)
            words[code] = (None if outcome is None else
                [outcome.observer, outcome.target, list(outcome.observer_ranking),
                 outcome.removed_good, outcome.own_value, outcome.other_after_removal])
        if list(words.values()).count(None) != expected:
            raise ValueError('The count for the website changed')
        result.append({'rows': rows, 'words': words})
    emit(OUT/'orders.js', 'DRAFTS', result, check)
    print("Checked the story, regions, Apple and Hilton inputs, photographs, literature and 1,458 draft trials.")


if __name__ == '__main__':
    main('--check' in sys.argv)
