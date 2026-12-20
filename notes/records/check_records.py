"""Recompute exhibit counts and examples in the seasonal evidence paper.

Standard library, Python 3.10+. This checks the printed summary and the Belgian
constructions. The portfolio directory separately verifies the minima used here.
"""
from collections import Counter
from csv import DictReader
from hashlib import sha256
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
RAW = ROOT / 'tourism' / 'eu27.csv'
CSV = ROOT / 'tourism' / 'portfolio' / 'portfolio.csv'


def read(path, digest):
    assert sha256(path.read_bytes()).hexdigest() == digest
    with path.open(encoding='utf8', newline='') as src:
        return list(DictReader(src))


def top(row):
    return sum(sorted(row, reverse=True)[:2])


def figures():
    source = read(RAW, 'e87aac0a85436e2e1eaee8b8c7f0843c30cbc882a399df4b1bd6ac0c31627712')
    info = read(CSV, '44ecb33b83d8573401c622b221c90b91e3fc20ad7b2e8f1aa9513a9d59dfad70')
    assert len(source) == 8703 and len(info) == 1136
    index = {}
    for r in source:
        if len(r['geo']) == 4:
            k = (r['geo'], int(r['year']), r['residence'])
            assert k not in index
            index[k] = r
    codes = {k[0] for k in index}
    assert len(codes) == 249
    keep, losses = {}, Counter()
    for code in codes:
        for year in range(2021, 2026):
            k = [(code, y, t) for y in (year-1, year) for t in ('DOM', 'FOR', 'TOTAL')]
            if any(key not in index for key in k):
                losses['absent'] += 1
                continue
            data = [index[key] for key in k]
            m = [[x[f'M{i:02d}'] for i in range(1, 13)] for x in data]
            if any('' in row for row in m):
                losses['missing'] += 1
                continue
            if any(x['flags'] for x in data):
                losses['flag'] += 1
                continue
            rows = [[int(n) for n in a] for a in m]
            for r, rec in zip(rows, data):
                assert min(r) >= 0 and sum(r) == int(rec['TOTAL']) > 0
            for j in (0, 3):
                assert [u+v for u,v in zip(*rows[j:j+2])] == rows[j+2]
            assert min(rows[5]) > 0
            keep[code, year] = rows
    assert losses == {'absent': 35, 'missing': 19, 'flag': 55}
    assert len(keep) == 1136 and set(keep) == {(r['geo'], int(r['year'])) for r in info}
    assert len({k[0] for k in keep}) == 245 and len({k[0][:2] for k in keep}) == 27
    for r in info:
        g, y = r['geo'], int(r['year'])
        rows = keep[g,y]
        for i, label in enumerate(('dom_up', 'for_up')):
            a, b = rows[i], rows[i+3]
            delta = top(b)*sum(a) - top(a)*sum(b)
            assert delta != 0 and int(r[label]) == int(delta > 0)
        assert 0 <= int(r['C']) <= int(r['F']) <= 11
    print('Table selection and both observed signs checked.', losses)
    return keep, info


def summaries(info):
    pos = [r for r in info if r['dom_up'] == r['for_up'] == '1']
    neg = [r for r in info if r not in pos]
    assert Counter((r['dom_up'],r['for_up']) for r in info) == {
        ('1','1'):132, ('0','0'):615, ('1','0'):187, ('0','1'):202}
    assert all(not r['single_no'] for r in pos)
    assert all((int(r['single_no']) > int(r['C'])) ==
               (int(r['joint']) == int(r['shortest'])) for r in neg)
    def bins(data, key):
        c = Counter(int(r[key]) for r in data)
        return [c[j] for j in range(12)]
    assert bins(pos,'C') == [0,0,102,26,4,0,0,0,0,0,0,0]
    assert bins(neg,'C') == [167,99,258,89,69,55,75,55,28,33,52,24]
    assert bins(pos,'F') == [0,0,0,0,0,1,0,2,6,2,1,120]
    assert bins(neg,'F') == [167,0,0,0,3,7,5,21,21,28,61,691]
    joint = [r for r in neg if int(r['joint'])]
    required = [r for r in joint if int(r['single_no']) > int(r['C'])]
    assert len(joint) == 143 and sum(int(r['joint']) for r in joint) == 463
    assert len(required) == 81 and sum(int(r['shortest']) for r in required) == 266
    assert len({r['geo'] for r in required}) == 54 and len({r['geo'][:2] for r in required}) == 18
    assert Counter(int(r['single_no'])-int(r['C']) for r in required)=={1:79,2:2}
    biggest = {(r['geo'],int(r['year']),int(r['C']),int(r['single_no'])) for r in required
               if int(r['single_no'])-int(r['C']) == 2}
    assert biggest == {('ES62',2021,4,6),('ES21',2024,7,9)}
    assert {(r['geo'], r['year']) for r in required if r['C']=='0'} == {('BE22','2022'), ('ITH2','2022')}
    assert Counter((r['dom_up'],r['for_up']) for r in required) == {
        ('0','0'):43, ('1','0'):18, ('0','1'):20}
    appearances = Counter(r['geo'] for r in info)
    assert sum(v==5 for v in appearances.values()) == 206
    assert len({c[:2] for c,v in appearances.items() if v==5}) == 24
    def counts(test):
        return tuple(sum(test(r) for r in a) for a in [info,neg,required,[r for r in neg if r['C']=='0']])
    assert [counts(lambda r:int(r['year'])==y) for y in range(2021,2026)] == [
        (211,186,8,45), (212,212,13,112), (234,231,18,8), (239,176,19,1), (240,199,23,1)]
    assert counts(lambda r: appearances[r['geo']]==5) == (1030,917,70,163)
    assert counts(lambda r: int(r['year'])>=2024) == (479,375,42,2)
    assert counts(lambda r: appearances[r['geo']]==5 and int(r['year'])>=2024) == (412,327,34,2)
    print('Histogram, strict and weak joint cases, and sensitivity checks agree.')


def one_august(keep):
    before0,before1,_,home,abroad,c = keep['BE34',2022]
    B = [sum(before0),sum(before1)]
    T = [sum(home),sum(abroad)]
    old = [top(before0),top(before1)]
    u,v = [n*r//b+1 for n,r,b in zip(old,T,B)]
    assert B == [1979519,537312] and T == [2007322,1193169] and old == [780682,283390]
    assert (top(home),top(abroad),u,v)==(619834,515285,791647,629304)
    assert home[6:8] == [347313,272521] and abroad[6:8] == [226092,289193]
    assert c == [127877,138418,169897,273330,275873,265383,573405,561714,234757,238388,172108,169341]
    assert (u-home[6], v-c[4], c[7]-(v-c[4])) == (444334,353431,208283)
    assert u-home[6]+v-c[4]-c[7] == 236051
    assert (u-c[4], v-abroad[7], u-c[4]+v-abroad[7]-c[6]) == (515774,340111,282480)
    def peaks(foreign):
        domestic = [n-f for n,f in zip(c,foreign)]
        assert min(domestic+foreign)>=0 and [sum(domestic),sum(foreign)] == T
        return top(domestic),top(foreign)
    for x in [0,208282,208283,208284,272521,280857,444333,444334,444335,c[7]]:
        f = [0]*12
        f[4], f[6], f[7] = c[4], abroad[6], c[7]-x
        other = [j for j in range(12) if j not in (4,6,7)]
        assert T[1]-sum(f) == 129490+x
        b,d = divmod(T[1]-sum(f),9)
        for j,i in enumerate(other):
            f[i] = b+(j<d)
        p,q = peaks(f)
        assert (p>=u,q>=v) == (x>=444334,x<=208283)
        if x==208283:
            assert (p,q)==(583113,629304)
        if x==444334:
            assert (p,q)==(791647,501965)
    # Outside July and August, reserve two free months from Apr, May, Jun.
    for j in range(12):
        if j in (6,7):
            continue
        i,k = [p for p in (3,4,5) if p!=j][:2]
        f = [0]*12
        f[j],f[7],f[k] = abroad[j],c[7],c[k]
        left = T[1]-sum(f)
        for m in range(12):
            if m not in (i,k,j,6,7):
                f[m]=min(c[m],left)
                left-=f[m]
        p,q=peaks(f)
        assert p>=u and q>=v and f[j]==abroad[j]
    # Every allowed choice in the one-night construction, independent of order.
    tried=0
    for H,L in [(6,7),(7,6)]:
        for C in (3,4):
            for J in range(12):
                if J in (H,L,C):
                    continue
                f = [66000]*12
                f[H],f[L],f[C],f[J]=549303,17933,17933,80000
                a,b = peaks(f)
                assert a>=799178 and b==629303
                for donor in range(12):
                    if donor in (H,J):
                        continue
                    for receiver in (H,J):
                        after=f.copy()
                        after[donor]-=1
                        after[receiver]+=1
                        p,q=peaks(after)
                        assert p>=799178 and q==629304
                        tried+=1
    assert tried==720
    print('Belgian ledger, threshold endpoints and',tried,'one-night exchanges checked.')


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run without -O so checks are active.')
    data,portfolio = figures()
    summaries(portfolio)
    one_august(data)
