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


def check(item, case):
    assert item['model'] == 'glm-5.3-flash'
    assert item['finish'] in ('stop', 'length') and item['arm'] in ARMS
    assert item['valid'] in ('0', '1') and item['relaxed_both'] in ('0', '1')
    ms, tokens = float(item['elapsed_ms']), int(item['total_tokens'])
    assert isfinite(ms) and ms > 0 and tokens > 0
    ok = item['valid'] == '1'
    if ok:
        assert item['finish'] == 'stop'
        regret, delta = int(item['regret']), int(item['depth_delta'])
        assert regret in (0, 1) and 1 <= int(case['depth'])+delta <= 8-len(case['known'])
    else:
        assert item['regret'] == item['depth_delta'] == ''
    col = ok and regret == 0
    value = ok and delta == 0
    strict = col and value
    relaxed = item['relaxed_both'] == '1'
    assert (not ok or strict == relaxed) and (not relaxed or item['finish'] == 'stop')
    return dict(valid=ok, column=col, depth=value, both=strict, relaxed=relaxed,
                length=item['finish'] == 'length', tokens=tokens, ms=ms)


def report(name, cases, shapes, data):
    ids = sorted(cases)
    print(name, len(ids), 'states', len(set(shapes.values())), 'graph signatures')
    totals = {}
    for arm in ARMS:
        results = [data[key, arm] for key in ids]
        grouped = defaultdict(list)
        for key, result in zip(ids, results):
            grouped[shapes[key]].append(result['both'])
        stats = {k: sum(t[k] for t in results) for k in results[0] if k != 'ms'}
        stats['median_ms'] = round(median(t['ms'] for t in results), 2)
        stats['equal_signature'] = round(mean(mean(a) for a in grouped.values()), 6)
        stats['both_depth_3_plus'] = sum(data[k, arm]['both'] for k in ids if int(cases[k]['depth']) >= 3)
        totals[arm] = stats['both']
        print(arm, stats)
    for x, y in combinations(ARMS, 2):
        gain, loss, p = paired(*([data[k, arm]['both'] for k in ids] for arm in (x, y)))
        assert gain-loss == totals[y]-totals[x]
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
    assert {r['panel'] for r in records} <= set(HASHES)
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
        if not data and name == 'holdout':
            print('holdout inputs verified, no scores in this release')
            continue
        assert data.keys() == requests.keys()
        totals = report(name, cases, shapes, data)
        if name == 'initial':
            assert totals == dict(bare=95, counts=98, network=141)
    print('PASS', len(records), 'score records')


if __name__ == '__main__':
    main()
