"""Reconstruct the fixed cohort without imputation. Standard library, Python 3.10+."""
from collections import Counter
from pathlib import Path
import csv
import hashlib
from itertools import combinations
import sys

HERE = Path(__file__).resolve().parent
HASH = 'e87aac0a85436e2e1eaee8b8c7f0843c30cbc882a399df4b1bd6ac0c31627712'
MONTHS = tuple(range(12))


def cases(root):
    source = root / 'eu27.csv'
    assert hashlib.sha256(source.read_bytes()).hexdigest() == HASH
    data = {}
    with source.open(encoding='utf-8-sig', newline='') as stream:
        for r in csv.DictReader(stream):
            key = r['geo'], int(r['year'])
            rec = data.setdefault(key,{})
            assert r['residence'] not in rec
            rec[r['residence']] = r
    coverage = Counter()
    pairs = []
    for geo, year in sorted(data):
        if (geo, year-1) not in data:
            continue
        coverage['adjacent'] += 1
        if len(geo) != 4:
            continue
        x = [data[geo,y] for y in (year-1,year)]
        values = [r for rows in x for r in rows.values()]
        if any(not r[f'M{m:02}'] for m in range(1,13) for r in values):
            coverage['missing'] += 1
            continue
        if any(r['flags'] for r in values):
            coverage['other_flags'] += 1
            continue
        def read(rows):
            assert set(rows)=={'TOTAL','DOM','FOR'}
            def counts(r):
                a = tuple(int(r[f'M{m:02}']) for m in range(1,13))
                assert min(a)>=0 and sum(a)==int(r['TOTAL'])>0
                return a
            d,f,c = (counts(rows[g]) for g in ('DOM','FOR','TOTAL'))
            assert c==tuple(map(sum,zip(d,f)))
            return d,f,c
        old = read(x[0])
        d,f,c = read(x[1])
        assert min(c)>0
        u,v = (sum(now)*sum(sorted(prev)[-2:])//sum(prev)
               for prev,now in zip(old,(d,f)))
        pairs.append((geo,year,d,f,c,u,v,old[:2]))
        coverage['retained'] += 1
    assert coverage==dict(adjacent=2168,missing=19,other_flags=55,retained=1136)
    return pairs


def peak(a):
    return sum(sorted(a)[-2:])


def low_peak(hidden, residual, high, runner):
    """Minimum peak with fixed two largest known cells and ascending free caps."""
    n = len(hidden)
    row = [high,runner]
    for cap in hidden:
        level, spare = divmod(residual,n)
        if cap > level:
            row.append(level + (spare > 0))
            if n>1:
                row.append(level + (spare > 1))
            break
        row.append(cap)
        residual -= cap
        n -= 1
    return peak(row)


# A negative label needs a joint feasibility test. U,V target one column
# (with a known partner) or two. Zero hidden demand is handled separately.
def joint_kind(hidden, r, s, x, xx, y, yy, U, V):
    """0 = passing completion exists, 1 = one group cannot rise, 2 = joint obstruction."""
    a,b,c,d = (hidden[::-1] + (0,0,0,0))[:4]
    if x+xx >= U or y+yy >= V:
        return int((x+xx < U and x+min(a,r) < U and min(a+b,r)<U)
                   or (y+yy < V and y+min(a,s) < V and min(a+b,s)<V))
    i,j = U-x,V-y
    one_i = i <= min(a,r)
    one_j = j <= min(a,s)
    two_i = U <= min(a+b,r)
    two_j = V <= min(a+b,s)
    if not ((one_i or two_i) and (one_j or two_j)):
        return 1
    if one_i and one_j and (i+j<=a or min(i,j)<=b):
        return 0
    if one_i and two_j and (i+V<=a+b or
            (i+V<=a+b+c and (i<=c or (i<=b and V<=a+c) or V<=b+c))):
        return 0
    if one_j and two_i and (j+U<=a+b or
            (j+U<=a+b+c and (j<=c or (j<=b and U<=a+c) or U<=b+c))):
        return 0
    if two_i and two_j:
        # With overlap choose the largest three capacities. Each pair
        # uses a and one other, with the larger demand getting a+b.
        lo,hi = sorted((U,V))
        if U+V<=a+b+c and lo<=a+c:
            return 0
        if U+V<=a+b+c+d:
            if lo<=c+d or (lo<=b+d and hi<=a+c):
                return 0
            if lo<=min(a+d,b+c) and hi<=max(a+d,b+c):
                return 0
    return 2


def evidence(d,f,c,u,v,passing):
    """One shortest positive or negative certificate, and all shortest counts."""
    order = sorted(MONTHS,key=c.__getitem__)
    result = None
    for k in range(12):
        first = None
        count = joint = 0
        for asked in combinations(MONTHS,k):
            asked_set = set(asked)
            free = tuple(i for i in order if i not in asked_set)
            hidden = tuple(c[i] for i in free)
            r = sum(d[i] for i in free)
            s = sum(f[i] for i in free)
            xx,x = sorted([0,0]+[d[i] for i in asked])[-2:]
            yy,y = sorted([0,0]+[f[i] for i in asked])[-2:]
            if passing:
                kind = int(low_peak(hidden,r,x,xx)>u and low_peak(hidden,s,y,yy)>v)
            else:
                kind = joint_kind(hidden,r,s,x,xx,y,yy,u+1,v+1)
            if result and kind == 1:
                return (*result,k)
            if kind:
                count += 1
                joint += kind==2
                if first is None:
                    first = asked
        if result is None and first is not None:
            result = k,first,count,joint
            if passing or joint < count:
                return (*result,'' if passing else k)
    raise ArithmeticError('Last month is implied by totals')



HEADER = ('geo','year','dom_up','for_up','C','example','shortest','joint','single_no','F','omit')


def actual(case):
    geo,year,d,f,c,u,v,old = case
    du,fu = peak(d)>u, peak(f)>v
    k,asked,count,joint,single = evidence(d,f,c,u,v,du and fu)
    return geo,year,int(du),int(fu),k,months(asked),count,joint,single


def months(indices):
    return ' '.join(str(j+1) for j in sorted(indices))


def report(row):
    _,_,du,fu,k,_,count,joint,single,cost,_ = row
    assert 0 <= k <= cost <= 11 and (k==0)==(cost==0)
    assert 0 <= joint <= count and count > 0
    label = 'yes' if du and fu else 'no'
    if label=='yes':
        assert not joint and single=='' and k<=4
    else:
        assert k<=single<=11 and (single>k)==(joint==count)
    return label


def summary(rows):
    out = Counter()
    for row in rows:
        label=report(row)
        out[label]+=1
        if row[7]:
            out['any_joint']+=1
            if row[7]==row[6]:
                out['joint_required']+=1
    print(out)
    for label in ['yes','no']:
        for pos in [4,9]:
            hist = Counter(row[pos] for row in rows if report(row)==label)
            print(label,HEADER[pos],[hist[j] for j in range(12)])


def run(root,output):
    sys.path.insert(0,str(root / 'adaptivity'))
    import frontier
    rows = []
    for case in cases(root):
        geo,year,d,f,c,u,v,_ = case
        row = actual(case)
        p = frontier.Problem(c,sum(d),u,v)
        cost,_,classes = frontier.fixed(p)
        rows.append((*row,cost,months(max(classes,key=len))))
    summary(rows)
    with output.open('w',encoding='utf8',newline='') as stream:
        w=csv.writer(stream,lineterminator='\n')
        w.writerow(HEADER)
        w.writerows(rows)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    import argparse
    import tempfile
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('root',type=Path,nargs='?',default=HERE.parent)
    parser.add_argument('--check',action='store_true',help='Compare in memory without changing the frozen CSV')
    args=parser.parse_args()
    target=HERE/'portfolio.csv'
    if args.check:
        with tempfile.TemporaryDirectory() as folder:
            copy=Path(folder)/'fresh.csv'
            run(args.root,copy)
            if copy.read_bytes()!=target.read_bytes():
                raise SystemExit('Retrospective evidence results changed')
    else:
        run(args.root,target)
