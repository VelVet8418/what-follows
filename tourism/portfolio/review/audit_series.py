"""Audit cohort selection and negative certificates. Python 3.10+, standard library.

Run python -B audit_series.py PATH_TO_TOURISM
Optionally append DIRECTORY_WITH_GISCO_JSON containing nuts-2021-units.json and
nuts-2024-units.json. The script does no networking and writes no files.
"""
from collections import Counter, defaultdict
from csv import DictReader
from hashlib import sha256
from itertools import combinations
from json import loads
from pathlib import Path
import sys

MONTHS = tuple(range(12))
COLS = ['TOTAL'] + [f'M{i:02d}' for i in range(1,13)]
GROUPS = ('DOM','FOR','TOTAL')


def read(path, digest):
    assert sha256(path.read_bytes()).hexdigest() == digest, path
    with path.open(encoding='utf-8',newline='') as f:
        yield from DictReader(f)


def cohort(root):
    source = defaultdict(dict)
    for row in read(root/'eu27.csv','e87aac0a85436e2e1eaee8b8c7f0843c30cbc882a399df4b1bd6ac0c31627712'):
        if len(row['geo'])==4:
            k = row['geo'],int(row['year'])
            assert row['residence'] not in source[k]
            source[k][row['residence']] = row
    codes = sorted({g for g,y in source})
    assert len(codes)==249
    for pair in [('NL31','NL35'),('NL33','NL36')]:
        old,new = (source[g,2023] for g in pair)
        assert all(old[t][m]==new[t][m] for m in COLS for t in GROUPS)
    reasons = Counter()
    kept = {}
    for g in codes:
        for y in range(2021,2026):
            lookup = [source.get((g,t),{}) for t in (y-1,y)]
            if any(set(rows)!=set(GROUPS) for rows in lookup):
                reasons['missing row'] += 1
                continue
            records = [rows[a] for rows in lookup for a in GROUPS]
            flags = any(row['flags'] for row in records)
            if any(not row[m] for row in records for m in COLS):
                assert flags
                reasons['blank and flagged'] += 1
                continue
            if flags:
                reasons['complete but flagged'] += 1
                continue
            cells = [tuple(int(row[m]) for m in COLS) for row in records]
            assert all(min(z)>=0 and sum(z[1:])==z[0]>0 for z in cells)
            assert all(a+b==c for k in [0,3] for a,b,c in zip(*cells[k:k+3]))
            kept[g,y] = cells
    assert reasons == {'missing row':35,'blank and flagged':19,'complete but flagged':55}
    print('Candidate slots',len(codes)*5,'excluded',dict(reasons))
    print('Versions with no eligible pair',sorted(set(codes)-{g for g,y in kept}))
    return codes,kept


def gisco(folder,codes):
    def version(y):
        return set(codes) & loads((folder/f'nuts-{y}-units.json').read_bytes()).keys()
    a,b = map(version,[2021,2024])
    assert a|b == set(codes) and (len(a),len(b))==(242,244)
    print('2021 only',sorted(a-b),'2024 only',sorted(b-a))


def demands(free,c,known,left,goal):
    # Enumerate all hidden subsets of size 0,1,2. For fixed size use the
    # best disclosed partners, with zero padding for unused places.
    high,second = sorted(known+[0,0],reverse=True)[:2]
    if high+second>=goal:
        return [((),0)]
    options = []
    if goal-high<=left:
        options.extend(((i,),goal-high) for i in free if c[i]>=goal-high)
    if goal<=left:
        options.extend(((i,j),goal) for i,j in combinations(free,2) if c[i]+c[j]>=goal)
    return options


def status(rows,c,goals,asked):
    free = [i for i in MONTHS if i not in asked]
    choices = []
    for row,goal in zip(rows,goals):
        known = [row[i] for i in asked]
        options = demands(free,c,known,sum(row)-sum(known),goal)
        if not options:
            return 'single'
        choices.append(options)
    # Allocate exclusive capacities first. Any collision must then be
    # resolved in the shared columns, exactly when the union is large enough.
    for a,u in choices[0]:
        ca = sum(c[i] for i in a)
        for b,v in choices[1]:
            if u+v<=ca+sum(c[i] for i in b if i not in a):
                return 'can pass'
    return 'joint'


def audit(root,kept):
    records = {}
    masks = ties = 0
    for row in read(root/'portfolio'/'portfolio.csv','44ecb33b83d8573401c622b221c90b91e3fc20ad7b2e8f1aa9513a9d59dfad70'):
        k = row['geo'],int(row['year'])
        assert k not in records
        cells = kept[k]
        goals = []
        for prev,now,key in zip(cells[:2],cells[3:5],['dom_up','for_up']):
            numer = now[0]*sum(sorted(prev[1:])[-2:])
            actual = prev[0]*sum(sorted(now[1:])[-2:])
            assert int(row[key])==int(actual>numer)
            ties += actual==numer
            goals.append(numer//prev[0]+1)
        records[k] = row
        if row['dom_up']==row['for_up']=='1':
            assert not int(row['joint'])
            continue
        d,f,c = (x[1:] for x in cells[3:])
        best,single = int(row['C']),int(row['single_no'])
        assert 0<=best<=single<=11
        for size in range(max(0,best-1),single+1):
            counts = Counter(status((d,f),c,goals,S) for S in combinations(MONTHS,size))
            if size<=best:
                masks += counts.total()
            if size<best:
                assert counts['joint']==counts['single']==0
            if size==best:
                assert counts['joint']==int(row['joint'])
                assert counts['joint']+counts['single']==int(row['shortest'])
            assert bool(counts['single'])==(size==single)
    assert records.keys()==kept.keys()
    print('Negative masks at C and C-1',masks,'exact share ties',ties)
    return records


def summary(records):
    appearances = Counter(g for g,y in records)
    def show(name,subset):
        items = [r for (g,y),r in records.items() if subset(g,y)]
        no = [r for r in items if r['dom_up']=='0' or r['for_up']=='0']
        some = [r for r in no if int(r['joint'])]
        allj = [r for r in some if r['joint']==r['shortest']]
        codes = {r['geo'] for r in allj}
        print(name,len(items),len(no),len(some),len(allj),len(codes),
              len({g[:2] for g in codes}),sum(int(r['joint']) for r in allj),
              sum(r['C']=='0' for r in no),len({r['geo'][:2] for r in items}))
        if name=='full':
            print('Joint shortest sets in all negative comparisons',sum(int(r['joint']) for r in some))
            print('Outcomes among all-joint records',dict(Counter(r['dom_up']+r['for_up'] for r in allj)))
            print('Extra months for a specific group',dict(Counter(int(r['single_no'])-int(r['C']) for r in allj)))
    print('sample all no some_joint all_joint codes_joint countries_joint sets_all_joint C_zero countries')
    for year in range(2021,2026):
        show(year,lambda g,y:y==year)
    show('full',lambda g,y:True)
    print('Code appearances',dict(sorted(Counter(appearances.values()).items())))
    show('balanced',lambda g,y:appearances[g]==5)
    show('late',lambda g,y:y>=2024)
    show('balanced_late',lambda g,y:appearances[g]==5 and y>=2024)


if __name__=='__main__':
    if not __debug__ or not 2<=len(sys.argv)<=3:
        raise SystemExit(__doc__)
    root = Path(sys.argv[1])
    codes,kept = cohort(root)
    if len(sys.argv)==3:
        gisco(Path(sys.argv[2]),codes)
    summary(audit(root,kept))
