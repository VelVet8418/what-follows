"""Reproduce synthetic two-batch witnesses, with direct row projections.

Run with --full for all published hits. Python 3.10+, standard library.
SPDX-License-Identifier: MIT
"""
import argparse
from collections import Counter
import csv
from functools import cache
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3] / 'notes' / 'sharp'))
from check_sharp import split, measure

# Pin each final layer so that a truncated data file cannot pass.
LIMITS = {
    'capacity': {6: 15, 7: 14, 8: 11},
    'total': {6: 15, 7: 15, 8: 11},
    'leader': {6: 13, 7: 9, 8: 8},
}


@cache
def partitions(n, total):
    """Partitions into n positive parts, split at a smallest part of one."""
    if n == 0:
        return int(total == 0)
    if total < n:
        return 0
    return partitions(n-1, total-1) + partitions(n, total-n)


def tally(kind, n, lo, hi):
    """Independent counts before recursive filters, using public margins."""
    raw = cases = 0
    for a in range(lo, hi+1):
        width = n-2 if kind == 'leader' else n-1
        for rest in combinations_with_replacement(range(a, 0, -1), width):
            c = (a,) + rest
            if kind == 'capacity':
                raw += sum(c)//2 * sum(c[:3])**2
                continue
            # c omits the leading column. For fixed smaller total r, count
            # second totals s >= r with r+s-sum(c) >= max(9, c[0]).
            floor, other = max(9, a), sum(c)
            upper = other+c[2]
            pairs = sum(max(0, upper+1-max(r, other+floor-r))
                        for r in range(floor, upper+1))
            cases += pairs
            raw += pairs*(1+sum(c[2:]))**2
    return cases, raw


def read(name):
    with (HERE / 'data' / name).open(encoding='utf8', newline='') as f:
        yield from csv.DictReader(f)


def ranges():
    totals, layers = {}, []
    for row in read('ranges.csv'):
        kind = row.pop('grid')
        t = {k: int(v) for k, v in row.items()}
        n, lo, hi = t['m'], t['lower'], t['upper']
        assert all(v >= 0 for v in t.values()) and 1 <= lo <= hi
        assert t['raw'] >= t['settings'] == t['fixed'] + t['follow'] + t['hits']
        summary = totals.setdefault((kind, n), Counter())
        assert summary['upper']+1 == lo
        if kind == 'total':
            assert lo == hi
            assert t['vectors'] == comb(hi+2, 2)*comb(2*hi+n-3, n-2)
            # Every positive vector summing to less than R is already
            # within the normal form for the fixed-total search.
            assert t['empty'] == sum(partitions(n, k) for k in range(n, hi))
            assert t['tails'] == t['cases'] == 0
            assert t['raw'] == (t['vectors']-t['empty'])*(hi-min(3, hi)+1)*(hi+1)
        else:
            assert kind in ('capacity', 'leader')
            width = n - int(kind == 'leader')
            assert t['tails' if kind == 'leader' else 'vectors'] == (
                comb(hi+width-1, width) - comb(lo+width-2, width))
            assert t['vectors' if kind == 'leader' else 'tails'] == t['empty'] == 0
            assert tally(kind, n, lo, hi) == (t['cases'], t['raw'])
        layers.append((kind, n, t))
        summary.update(t)
        summary['upper'] = hi
    assert {k: t['upper'] for k, t in totals.items()} == {
        (kind, n): bound for kind, row in LIMITS.items() for n, bound in row.items()}
    for k, t in sorted(totals.items()):
        print(*k, 'through', t['upper'], 'raw', t['raw'], 'hits', t['hits'])
    return layers


def main():
    if not __debug__:
        raise SystemExit('Use Python without -O.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full', action='store_true')
    args = parser.parse_args()
    layers = ranges()
    cases = list(read('two-extra.csv'))
    seen = set()
    summary = Counter()
    for index, row in enumerate(cases):
        c = tuple(map(int, row.pop('capacities').split()))
        a = {k: int(v) for k, v in row.items()}
        key = (c, a['R'], a['U'], a['V'])
        assert key not in seen and c == tuple(sorted(c, reverse=True)) and min(c)>0
        seen.add(key)
        assert a['D']+2 == a['B2'] == a['F'] == a['P'] and a['Cmax'] == 3
        assert 0 < a['passing'] < a['feasible']
        summary[a['D']] += 1
        if args.full or index == 0:
            passed, failed = split(c, a['R'], 3, 3, a['U'], a['V'])
            assert (len(passed), len(passed)+len(failed)) == (a['passing'], a['feasible'])
            costs, _, _, _ = measure(c, passed, failed)
            assert tuple(costs) == tuple(a[k] for k in ('Cmax', 'D', 'B2', 'F', 'P'))
            summary['rows'] += a['feasible']
            summary['positive'] += a['passing']
            summary['replayed'] += 1
    matched = set()
    for grid, n, t in layers:
        def in_range(c, r, u, v):
            if len(c) != n:
                return False
            s = sum(c)-r
            peak = sum(c[:3])
            if grid == 'total':
                return (t['lower'] <= r <= t['upper'] and r <= sum(c) and
                        c[2] <= 2*r and c[0] <= c[2]+r and
                        min(3, r) <= u <= r and peak-r <= v <= peak)
            if grid == 'capacity':
                return (t['lower'] <= c[0] <= t['upper'] and 1 <= r <= s and
                        1 <= min(u, v) <= max(u, v) <= peak)
            floor = max(9, c[1])
            slack = sum(c[3:])
            return (t['lower'] <= c[1] <= t['upper'] and c[0] >= floor and
                    floor <= r <= s <= sum(c[1:])+c[3] and
                    r-slack <= u <= r and s-slack <= v <= s)
        covered = {case for case in seen if in_range(*case)}
        assert len(covered) == t['hits'], (grid, n, t['upper'])
        matched.update(covered)
    assert matched == seen
    print('PASS', dict(summary))


if __name__ == '__main__':
    main()
