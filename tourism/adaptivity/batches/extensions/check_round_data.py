"""Verify the synthetic round census. Use --extreme or --full for direct replay.

Python 3.10+, standard library. See ROUND_GRIDS.md for a fresh C search.
SPDX-License-Identifier: MIT
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import csv
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path

from check_rounds import EXAMPLES, Replay, ways

DATA = Path(__file__).resolve().parent / 'data'
METRICS = 'prefix fixed two three four five six'.split()
# Committed end points. A missing final layer must fail the coverage check.
RANGES = {'rounds': {6: 6, 7: 6, 8: 6, 9: 6},
          'diagonal': {6: 6, 7: 6, 8: 8, 9: 8, 10: 7}}


def read(name, fields):
    with (DATA / name).open(encoding='utf8', newline='') as stream:
        rows = csv.DictReader(stream)
        assert rows.fieldnames == fields.split()
        for row in rows:
            assert None not in row and None not in row.values()
            yield row


def cases():
    entries = {}
    for row in read('round-witnesses.csv', 'm capacities R U V D rounds passing feasible roots'):
        c = tuple(map(int, row['capacities'].split()))
        n, r, u, v, d, a, yes, total = (int(row[k]) for k in
                                        'm R U V D rounds passing feasible'.split())
        names = row['roots']
        assert len(c) == n and c == tuple(sorted(c, reverse=True)) and min(c) > 0
        assert 1 <= r <= sum(c)//2 and 1 <= min(u, v) <= max(u, v) <= sum(c[:3])
        assert 4 <= a <= d <= n-2 and 0 < yes < total == ways(c, r)
        assert names and ''.join(sorted(set(names))) == names
        assert all('A' <= k < chr(65+n) for k in names)
        assert all((chr(65+i) in names) == (chr(65+j) in names)
                   for i in range(n) for j in range(i) if c[i] == c[j])
        key = (c, r, u, v)
        assert key not in entries
        entries[key] = (d, a, yes, total, names)
    for c, r, u, v, total, yes, names in EXAMPLES[1:]:
        d = len(c)-2
        assert entries[c, r, u, v] == (d, d, yes, total, names)
    return entries


def coverage(entries):
    bounds = {kind: {} for kind in RANGES}
    matched = set()
    diag = set()
    totals = Counter()
    for row in read('round-grids.csv', 'grid m lower upper vectors raw prefix fixed two '
                    'three four five six diagonal'):
        kind = row['grid']
        n, lo, hi, count, raw, hits = (int(row[f]) for f in
                                       'm lower upper vectors raw diagonal'.split())
        assert 1 <= lo <= hi <= RANGES[kind][n]
        assert bounds[kind].get(n, 0)+1 == lo
        bounds[kind][n] = hi
        assert count == comb(n+hi-1, n)-comb(n+lo-2, n)
        vectors = ((b,)+t for b in range(lo, hi+1)
                   for t in combinations_with_replacement(range(b, 0, -1), n-1))
        assert raw == sum(sum(c)//2*sum(c[:3])**2 for c in vectors)
        layer = {k for k in entries if len(k[0]) == n and lo <= k[0][0] <= hi}
        special = {k for k in layer if entries[k][:2] == (n-2, n-2)}
        assert hits == len(special)
        if kind == 'rounds':
            values = [raw] + [int(row[f]) for f in METRICS]
            assert all(x >= y >= 0 for x, y in zip(values, values[1:]))
            for j, f in enumerate(METRICS[3:], 3):
                assert int(row[f]) == sum(entries[k][1] > j for k in layer)
            matched.update(layer)
        else:
            assert all(row[f] == '' for f in METRICS)
            matched.update(special)
            diag.update(special)
        totals[kind] += raw
    assert bounds == RANGES and matched == entries.keys()
    assert diag == {k for k in entries if entries[k][0] == entries[k][1] == len(k[0])-2}
    print('Settings by overlapping search', dict(totals), 'diagonal hits', len(diag))
    print('Distinct settings', len(entries), 'by minimum rounds',
          dict(sorted(Counter(t[1] for t in entries.values()).items())))
    print('Passing and feasible setting-row pairs',
          sum(t[2] for t in entries.values()), sum(t[3] for t in entries.values()), flush=True)
    return diag


def replay(item):
    (c, r, u, v), (d, a, yes, total, names) = item
    g = Replay(c, r, u, v)
    try:
        assert (len(g.rows), g.total) == (yes, total)
        assert g.win(d, a) and not g.win(d, a-1), item
        # When a == d the losing test already rules out d-1 singleton reads.
        if a < d:
            assert not g.win(d-1, d-1), item
        else:
            assert not g.roots(d, 2)
        assert ''.join(chr(65+i) for i, in g.roots(d)) == names
        if a == d == len(c)-2:
            assert g.win(d+1, 1)
    finally:
        g.clear()
    return 1


def main():
    if not __debug__:
        raise SystemExit('Run without -O.')
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--full', action='store_true', help='replay every setting')
    mode.add_argument('--extreme', action='store_true', help='replay every D = rounds = m-2')
    parser.add_argument('--jobs', type=int, default=1)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('--jobs must be positive')
    entries = cases()
    diag = coverage(entries)
    keys = sorted(entries if args.full else diag)
    if not args.full and not args.extreme:
        keys = keys[:1]
    items = [(k, entries[k]) for k in keys]
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for j, result in enumerate(pool.map(replay, items), 1):
            assert result == 1
            if j % 50 == 0 or j == len(keys):
                print('Direct replay', j, '/', len(keys), flush=True)
    print('PASS')


if __name__ == '__main__':
    main()
