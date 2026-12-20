"""OpenAlex title screen, frozen v1. No abstracts or full texts are stored.

The default run rechecks the published snapshot. To sample the live index, choose
an empty directory -- never overwrite the evidence underlying a result.
"""
import argparse
import collections
import datetime
import hashlib
import json
from pathlib import Path
import re
import time
import unicodedata
from urllib.parse import urlencode
from urllib.request import Request, urlopen

HOME = Path(__file__).resolve().parent
URL = 'https://api.openalex.org/works'
QUERIES = {
    0: ('tourism', 'tourism seasonality'),
    1: ('tourism', 'visitor dispersal'),
    2: ('tourism', 'overtourism crowding'),
    3: ('fairness', 'envy free allocation'),
    4: ('fairness', 'picking sequences'),
    5: ('fairness', 'envy freeness'),
    7: ('disclosure', 'geographical segment'),
    8: ('disclosure', 'disaggregated disclosures'),
    9: ('method', 'ecological inference'),
    11: ('method', 'transportability causal'),
    12: ('method', 'Simpson paradox'),
    13: ('tourism', 'tourist seasonality'),
    14: ('disclosure', '"segment reporting"'),
    15: ('fairness', '"fair division" picking'),
    16: ('fairness', '"Borda" "draft"'),
    17: ('method', '"partial identification" "bounds"'),
    18: ('tourism', '"tourism" "spatial aggregation"'),
}
ROUTES = {
    'tourism': r'touri(?:s|z)|(?:visitors?|visitor flows?).{0,30}dispersal|dispersal.{0,25}visitors?',
    'fairness': r'envy|envie.?free|jealous|fair division|fair allocation|borda|fairness|egalitarian|\befx\b|^manipulating picking sequences|picking sequences? for chores',
    'disclosure': r'segment.{0,16}(?:report|disclos|account|information)|segment(?:s|ed)? (?:data|profit|earnings|financ|perform)|(?:financ|corporate|revenue|business|income|firm|company|stock|audit|return|industr|earning|capital|account).{0,55}segment|disclos',
    'method': r'ecological inference|ecological fallac|ecologic inference|simpson.{0,32}paradox|paradox.{0,32}simpson|partial identification|transportab.{0,100}causal|causal.{0,100}transportab|partial identifiability',
}
LENSES = {
    'aggregation': r'aggregat|geographic|spatial|multiscale|ecological (inference|fallac)|simpson',
    'limits': r'\bbounds\b|(?:upper|lower|sharp|tight|optimal) bound|partial identification|partial identifiability|extremal|impossib|sensitivity|uncertaint|robust',
    'change': r'(?:trend|change|temporal|time series|longitudinal|annual|dynamics?|evolution|shift|before and after)',
    'replication': r'replicat|reproduc|revisit|reassessment|re-analysis|reanalysis|counterexample',
    'proof': r'formali[zs]|proof|theorem|algorithm|complexity|efficient|polynomial|computat|guarantee|certifi',
    'fairness': r'envy|inequalit|fair|equit|equity|justice',
    'measurement': r'index|gini|indicator|decompos|measur|concentration|ranking|metric',
    'disclosure': r'disclos|segment report|financial reporting|proprietary cost',
}
FIELDS = 'id,doi,title,publication_year,type,is_retracted,open_access'
CUTOFF = '2026-12-20'


def request_url(i, page):
    return URL + '?' + urlencode({'filter': f'title.search:{QUERIES[i][1]},to_publication_date:{CUTOFF}',
                                  'per_page': 100, 'page': page, 'select': FIELDS})


def normalized(title):
    return ' '.join(unicodedata.normalize('NFKC', title).split()).casefold()


def screen(rec):
    text = normalized(rec['title'])
    if rec['retracted']:
        return 'flagged'
    if not text or len(text) > 300 or '<' in text or 'http' in text:
        return 'format'
    if not any(re.search(ROUTES[QUERIES[i][0]], text) for i in rec['query']):
        return 'route'
    # These false positives surfaced in the exploratory v1 inspection.
    if re.search(r'\bpollen dispersal\b|^radon as a tracer\b', text):
        return 'off_topic'
    return 'index'


def annotate(rec):
    text = normalized(rec['title'])
    rec['lens'] = [name for name, regex in LENSES.items() if re.search(regex, text)]
    rec['track'] = sorted({QUERIES[i][0] for i in rec['query'] if re.search(ROUTES[QUERIES[i][0]], text)})
    return rec


def fetch(folder):
    folder.mkdir(exist_ok=False, parents=True)
    for i in QUERIES:
        for page in range(1, 11):
            url = request_url(i, page)
            print(QUERIES[i][1], page, flush=True)
            with urlopen(Request(url, headers={'User-Agent':'WhatFollows/1.0 (https://github.com/VelVet8418/what-follows)'}), timeout=90) as f:
                data = f.read()
            json.loads(data)
            (folder/f'{i:02}_{page:02}.json').write_bytes(data)
            time.sleep(1.2)
            if page * 100 >= json.loads(data)['meta']['count']:
                break


def read_pages(folder):
    seen = {}
    manifest = []
    for i, (route, title) in QUERIES.items():
        files = sorted(folder.glob(f'{i:02}_*.json'))
        n = 0
        if not files:
            raise ValueError(f'No pages for {title}')
        meta = {'id': i, 'track': route, 'q': title, 'first_page': request_url(i, 1), 'sha256': []}
        for page, file in enumerate(files, 1):
            data = file.read_bytes()
            d = json.loads(data)
            if d['meta']['page'] != page:
                raise ValueError('Incomplete pages')
            if page == 1:
                meta['reported'] = d['meta']['count']
            meta['sha256'].append(hashlib.sha256(data).hexdigest())
            for raw in d['results']:
                n += 1
                work = raw['id'].rsplit('/', 1)[-1]
                doi = (raw['doi'] or '').removeprefix('https://doi.org/')
                rec = {'id': work, 'doi': doi, 'title': raw['title'] or '', 'year': raw['publication_year'],
                       'type': raw['type'], 'retracted': raw['is_retracted'],
                       'oa': raw['open_access']['is_oa'], 'query': []}
                if not re.fullmatch(r'W[0-9]+', work):
                    raise ValueError(work)
                if work not in seen:
                    seen[work] = rec
                if i not in seen[work]['query']:
                    seen[work]['query'].append(i)
        meta['received'] = n
        manifest.append(meta)
    return sorted(seen.values(), key=lambda r: r['id']), manifest


def write(out, name, data, indent=None):
    (out/name).write_text(json.dumps(data, ensure_ascii=False, indent=indent, separators=(',', ':') if not indent else None)+'\n', encoding='utf8', newline='\n')


def summarise(index, rejected, log):
    sizes = collections.Counter(t for r in index for t in r['track'])
    counts = collections.Counter((t, k) for r in index for t in r['track'] for k in r['lens'])
    return {
        'queries': len(log), 'hits': sum(r['received'] for r in log),
        'works': len(index)+len(rejected), 'index': len(index),
        'exclusions': dict(collections.Counter(r['why'] for r in rejected)),
        'with_doi': sum(bool(r['doi']) for r in index),
        'oa_flag': sum(bool(r['oa']) for r in index),
        'track_counts': dict(sizes), 'lens_counts': {t: {k: counts[t,k] for k in LENSES} for t in ROUTES},
    }


def build(folder, out):
    out.mkdir(exist_ok=False, parents=True)
    rows, log = read_pages(folder)
    yes, no = [], []
    for r in rows:
        reason = screen(r)
        if reason == 'index':
            yes.append(annotate(r))
        else:
            no.append({'id':r['id'], 'query':r['query'], 'why':reason})
    write(out, 'queries.json', log, 2)
    write(out, 'works.json', yes)
    write(out, 'excluded.json', no)
    write(out, 'summary.json', summarise(yes, no, log), 2)
    audit(out)


def audit(folder=HOME):
    load = lambda name: json.loads((folder/(name+'.json')).read_bytes())
    log, yes, no = map(load, ('queries','works','excluded'))
    if len({r['id'] for r in yes+no}) != len(yes)+len(no):
        raise ValueError('Repeated identifier')
    if [q['id'] for q in log] != list(QUERIES):
        raise ValueError('Changed queries')
    for r in yes:
        if screen(r) != 'index' or annotate(r.copy()) != r:
            raise ValueError(r['id'])
    for q in log:
        if q['first_page'] != request_url(q['id'],1) or q['received'] != sum(q['id'] in r['query'] for r in yes+no):
            raise ValueError(f"Query mismatch: {q['id']}. Check for drifting live pages.")
    info = summarise(yes,no,log)
    if info != load('summary'):
        raise ValueError('Inconsistent published counts')
    print(json.dumps(info,ensure_ascii=False))


if __name__ == '__main__':
    p = argparse.ArgumentParser(description='Recheck offline, or run a fresh title search in a new directory.')
    p.add_argument('--new', type=Path, help='new output path')
    p.add_argument('--pages', type=Path, help='optional pre-downloaded raw API pages')
    args = p.parse_args()
    if args.new:
        pages = args.pages or args.new/'raw'
        if not args.pages:
            fetch(pages)
        build(pages,args.new/'snapshot')
    elif args.pages:
        p.error('--pages requires --new')
    else:
        audit()
