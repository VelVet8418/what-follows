"""Check exact synthetic labels, prompt manifests and paired score arithmetic.

This script does not call a model. The recorded score fields are observations.
SPDX-License-Identifier: MIT
"""
import argparse
from collections import Counter, defaultdict
from itertools import combinations
from math import comb, isfinite
from statistics import mean, median

from decision_bank import check_census, load
from decision_panel import ARMS, HASHES, holdout, manifest, panel


def paired(start, end):
    wins = sum(y and not x for x, y in zip(start, end, strict=True))
    losses = sum(x and not y for x, y in zip(start, end, strict=True))
    n = wins+losses
    p = min(1, 2*sum(comb(n, i) for i in range(min(wins, losses)+1))/2**n)
    return wins, losses, p


def check(item, case, arms=ARMS):
    assert item['model'] == 'glm-5.3-flash'
    assert item['finish'] in ('stop', 'length') and item['arm'] in arms
    assert item['valid'] in ('0', '1') and item['relaxed_both'] in ('0', '1')
    ms, tokens = float(item['elapsed_ms']), int(item['total_tokens'])
    assert isfinite(ms) and ms > 0 and tokens > 0
    ok = item['valid'] == '1'
    if ok:
        assert item['finish'] == 'stop'
        regret, delta = int(item['regret']), int(item['depth_delta'])
        d = int(case['depth'])
        costs = {int(v) for k, v in case.items() if k.startswith('cost_') and v}
        assert d+regret in costs and regret in (0, 1) and 1 <= d+delta <= 8-len(case['known'])
    else:
        assert item['regret'] == item['depth_delta'] == ''
    col = ok and regret == 0
    value = ok and delta == 0
    strict = col and value
    relaxed = item['relaxed_both'] == '1'
    assert (not ok or strict == relaxed) and (not relaxed or item['finish'] == 'stop')
    return dict(valid=ok, column=col, depth=value, both=strict, relaxed=relaxed,
                length=item['finish'] == 'length', tokens=tokens, ms=ms)


def report(name, cases, shapes, data, arms=ARMS):
    ids = sorted(cases)
    print(name, len(ids), 'states', len(set(shapes.values())), 'graph signatures')
    totals = {}
    for arm in arms:
        results = [data[key, arm] for key in ids]
        grouped = defaultdict(list)
        for key, result in zip(ids, results):
            grouped[shapes[key]].append(result['both'])
        stats = {k: sum(t[k] for t in results) for k in results[0] if k != 'ms'}
        stats['median_ms'] = round(median(t['ms'] for t in results), 2)
        stats['equal_signature'] = round(mean(mean(a) for a in grouped.values()), 6)
        stats['both_depth_3_plus'] = sum(data[k, arm]['both'] for k in ids if int(cases[k]['depth']) >= 3)
        stats['both_by_depth'] = {
            d: sum(data[k, arm]['both'] for k in ids if int(cases[k]['depth']) == d)
            for d in sorted({int(cases[k]['depth']) for k in ids})
        }
        totals[arm] = tuple(stats[k] for k in
                            ('valid', 'column', 'depth', 'both', 'relaxed', 'length',
                             'tokens', 'both_depth_3_plus'))
        print(arm, stats)
    for x, y in combinations(arms, 2):
        gain, loss, p = paired(*([data[k, arm]['both'] for k in ids] for arm in (x, y)))
        assert gain-loss == totals[y][3]-totals[x][3]
        common = [k for k in ids if data[k, x]['valid'] and data[k, y]['valid']]
        print('valid in both arms', len(common), 'correct',
              [sum(data[k, arm]['both'] for k in common) for arm in (x, y)])
        print(x, 'to', y, 'gained', gain, 'lost', loss, 'paired p', format(p, '.8g'))
    return totals


def main():
    if not __debug__:
        raise SystemExit('Use Python without -O.')
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--full', action='store_true', help='rebuild all 3,695 states')
    args = ap.parse_args()
    if args.full:
        check_census()
    records = load('decision-scores.csv')
    assert len(records) == 648 and {r['panel'] for r in records} == set(HASHES)
    seen = set()
    for name, source, generate, size, n_shapes in (
        ('initial', [a for a in load() if a['panel'] == '1'], panel, 144, 41),
        ('holdout', load('decision-holdout.csv'), holdout, 72, 72),
    ):
        cases = {r['id']: r for r in source}
        shapes, requests = {}, {}
        for key, texts, display, sig, n in generate():
            assert sig not in seen and key not in shapes
            shapes[key] = sig
            for arm in ARMS:
                requests[key, arm] = texts[arm]
        assert len(source) == len(cases) == size and shapes.keys() == cases.keys()
        assert len(set(shapes.values())) == n_shapes and manifest(requests) == HASHES[name]
        seen.update(shapes.values())
        data = {}
        for row in records:
            if row['panel'] == name:
                key, arm = row['id'], row['arm']
                assert (key, arm) not in data
                data[key, arm] = check(row, cases[key])
        assert data.keys() == requests.keys()
        totals = report(name, cases, shapes, data)
        if name == 'initial':
            assert totals == dict(bare=(104, 98, 96, 95, 100, 33, 1228443, 15),
                                  counts=(101, 98, 100, 98, 111, 24, 1207020, 24),
                                  network=(142, 142, 141, 141, 141, 1, 388575, 46))
        else:
            assert totals == dict(bare=(15, 13, 13, 13, 14, 55, 1080449, 1),
                                  counts=(14, 13, 14, 13, 13, 57, 1096001, 1),
                                  network=(71, 70, 70, 69, 69, 1, 314976, 53))
    print('PASS', len(records), 'score records')


if __name__ == '__main__':
    main()
