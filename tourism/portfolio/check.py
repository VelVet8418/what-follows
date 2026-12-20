"""Cross-check against direct enumeration on tiny inputs and independent project solvers."""
from itertools import combinations,combinations_with_replacement,product
from pathlib import Path
import csv
import sys

from portfolio import HERE,MONTHS,cases,joint_kind,low_peak,months,peak


def tiny():
    checks = 0
    tops = list(combinations_with_replacement(range(3),2))
    for n in range(6):
        for c in combinations_with_replacement(range(1,4),n):
            # Hidden rows at each mass, retaining enough information to append fixed cells.
            outcomes = [set() for _ in range(sum(c)+1)]
            def best(z):
                return tuple(sorted((*z,0,0))[-2:])
            for a in product(*(range(t+1) for t in c)):
                b = tuple(t-w for t,w in zip(c,a))
                outcomes[sum(a)].add((best(a),best(b)))
            for r,possible in enumerate(outcomes):
                s = sum(c)-r
                for (xx,x),(yy,y) in product(tops,repeat=2):
                    scores = {(peak((*a,x,xx)),peak((*b,y,yy))) for a,b in possible}
                    assert low_peak(c,r,x,xx)==min(i for i,j in scores)
                    assert low_peak(c,s,y,yy)==min(j for i,j in scores)
                    mx,my = max(i for i,j in scores),max(j for i,j in scores)
                    for u,v in product(range(1,8),repeat=2):
                        truth = 0 if any(i>=u and j>=v for i,j in scores) else (
                            1 if mx<u or my<v else 2)
                        assert joint_kind(c,r,s,x,xx,y,yy,u,v)==truth,(c,r,s,x,xx,y,yy,u,v)
                        checks += 1
    print('Exhaustive small threshold checks',checks,flush=True)


def forced_failure(d,f,c,u,v,asked):
    # Maximum over every pair for each row, independently. No joint constraint here.
    free = sorted((z for j,z in enumerate(c) if j not in asked),reverse=True)
    for row,cap in ((d,u),(f,v)):
        known = sorted([row[j] for j in asked]+[0,0],reverse=True)
        left = sum(row)-sum(known)
        if max(sum(known[:2]),known[0]+min(free[0],left),min(sum(free[:2]),left))<=cap:
            return True
    return False



def belgium(case,p,solver):
    govt,yr,d,f,c,u,v,old=case
    assert (govt,yr)==('BE34',2022)
    assert (peak(old[0]),sum(old[0]),sum(d),u+1)==(780682,1979519,2007322,791647)
    assert (peak(old[1]),sum(old[1]),sum(f),v+1)==(283390,537312,1193169,629304)
    assert (d[6],f[6],c[7])==(347313,226092,561714)
    assert sorted(c,reverse=True)[:4]==[c[6],c[7],c[4],c[3]]
    assert (c[4],c[3])==(275873,273330)
    assert u+1-d[6]+v+1-c[4]-c[7]==236051
    assert solver.resolve(p,{}) is None
    assert solver.resolve(p,{6:d[6]}) is False
    assert solver.resolve(p,{7:d[7]}) is False
    assert solver.resolve(p,{6:c[6],4:c[4],7:0,3:0}) is True
    for entire in [c[7],0]:
        # The two completions assign all August nights to one group.
        left=sum(d)-d[6]-entire
        assert 0<=left<=sum(c)-c[6]-c[7]
        assert d[6]+entire>u or f[6]+c[7]-entire>v


def crosscheck(root,filename):
    sys.path.insert(0,str(root))
    sys.path.insert(0,str(root/'adaptivity'))
    import questions,frontier
    masks=pos=neg=0
    with filename.open(encoding='utf8',newline='') as stream:
        for case,line in zip(cases(root),csv.DictReader(stream),strict=True):
            g,t,d,f,c,u,v,old = case
            assert (line['geo'],int(line['year']))==(g,t)
            p=frontier.Problem(c,sum(d),u,v)
            k = int(line['C'])
            if (g,t)==("BE34",2022):
                belgium(case,p,frontier)
            truth = p.decision(d)
            assert int(line['dom_up'])==(peak(d)>u) and int(line['for_up'])==(peak(f)>v)
            assert 0<=k<=int(line['F'])<=11
            if truth:
                pos += 1
                best=questions.Audit(old,(d,f)).minimum_questions()
                assert k==len(best[0]) and len(best)==int(line['shortest'])
                assert ' '.join(map(str,best[0]))==line['example']
                assert not int(line['joint']) and not line['single_no']
                continue
            neg += 1
            count=joint=0
            for size in range(max(0,k-1),k+1):
                for asked in combinations(MONTHS,size):
                    masks+=1
                    state = frontier.resolve(p,{j:d[j] for j in asked})
                    assert state is not True
                    if state is False:
                        assert size==k,(g,t,size)
                        if not count:
                            assert months(asked)==line['example']
                        count += 1
                        joint += not forced_failure(d,f,c,u,v,asked)
            assert (count,joint)==(int(line['shortest']),int(line['joint']))
            s=int(line['single_no'])
            assert s>=k
            if joint==count:
                assert s>k
                for size in range(k+1,s+1):
                    possible=any(forced_failure(d,f,c,u,v,a) for a in combinations(MONTHS,size))
                    assert possible==(size==s)
            else:
                assert s==k
    print('Yes records',pos,'No records',neg,'Negative masks',masks)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    tiny()
    crosscheck(Path(sys.argv[1]) if len(sys.argv)>1 else HERE.parent,
               HERE/'portfolio.csv')
