"""Cross-check round masks against labelled reply partitions on synthetic ledgers.

Run with --cc PATH_TO_C_COMPILER. No cached search result is read.
Python 3.10+, 64-bit little endian. SPDX-License-Identifier: MIT
"""
import argparse
from collections import Counter, defaultdict
import ctypes as ct
from itertools import combinations_with_replacement
from math import prod
from pathlib import Path
from random import Random
import subprocess
import sys
from tempfile import TemporaryDirectory

import diagonal
from check_rounds import EXAMPLES, Replay, tables
from rank_grid import compile_grid
from round_grid import RoundScan


def direct(c, stats):
    """Group equivalent inclusive cutoffs, without using any packed state."""
    out = {}
    n = len(c)
    peak = sum(c[:3])
    for r in range(1, sum(c)//2+1):
        rows = list(tables(c, r))
        events = [(sum(sorted(x)[-3:]), sum(sorted(w-a for w, a in zip(c, x))[-3:]))
                  for x in rows]
        stats['rows'] += len(rows)
        stats['thresholds'] += peak**2
        labels = defaultdict(list)
        for u in range(1, peak+1):
            for v in range(1, peak+1):
                bits = bytes(a >= u and b >= v for a, b in events)
                labels[bits].append((u,v))
        stats['labelings'] += len(labels)
        for bits, thresholds in labels.items():
            # At a label change, find the first differing coordinate of
            # consecutive rows. Their maximum gives the shortest prefix.
            prefix = max((next(i+1 for i,(a,b) in enumerate(zip(x,y)) if a != b)
                          for x,y,z,w in zip(rows,rows[1:],bits,bits[1:]) if z != w),default=0)
            if prefix <= 4:
                continue
            graph = Replay(c,r,*thresholds[0],rows=rows,peaks=events)
            try:
                depth = next((d for d in range(3,prefix) if graph.win(d,d)),prefix)
                if 4 <= depth < prefix:
                    rounds = next(a for a in range(1,depth+1) if graph.win(depth,a))
                    for u,v in thresholds:
                        out[r,u,v,depth] = rounds
            finally:
                graph.clear()
    return out


def read_masks(engine, c, *, r0=None, d0=None):
    got = {}
    for r,d,mask in engine.masks(c, r0=r0, d0=d0):
        for a,flags in enumerate(mask):
            for u,v in engine.labels(c,flags):
                assert max(u,v) <= sum(c[:3])
                key = (r,u,v,d)
                assert got.get(key,0) == a
                got[key] = a+1
    return got


def diagonal_check(c, all_costs, targets, r0=None):
    want = sorted([(*key,a) for key,a in all_costs.items() if key[-1] == a == len(c)-2])
    assert sorted(diagonal.test(c, r0=r0)['hits']) == want, (c,want)
    for engine in targets:
        assert sorted(diagonal.test(c, r0=r0, engine=engine)['hits']) == want, (c,want)


def main():
    if not __debug__ or ct.sizeof(ct.c_void_p) != 8 or sys.byteorder != 'little':
        raise SystemExit('Use 64-bit little-endian Python without -O.')
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--cc')
    ap.add_argument('--native',action='store_true')
    ap.add_argument('--samples',type=int,default=12)
    ap.add_argument('--library', type=Path, help=argparse.SUPPRESS)
    args = ap.parse_args()
    if args.samples < 1:
        ap.error('positive sample count needed')
    if args.library is not None:
        check(args.library, args.samples)
        return
    # Only the child loads the library. Windows then allows the parent
    # to remove the file as soon as the subprocess exits.
    with TemporaryDirectory(prefix='wf-round-test-') as folder:
        lib = compile_grid(Path(folder), args.cc, 8, args.native, rounds=True)
        subprocess.run([sys.executable, '-B', __file__, '--library', str(lib),
                        '--samples', str(args.samples)], check=True)
    print('PASS')


def check(lib, count):
    stats = Counter()
    rnd = Random(230726)
    small = RoundScan(lib,8,10)
    large = RoundScan(lib,8,20)
    diagonal.setup(lib,8,19)
    targets = [diagonal.targeted_engine(lib,8,power) for power in (10,19)]
    for n in range(6,10):
        candidates = [c for c in combinations_with_replacement(range(5,0,-1),n)
                      if prod(a+1 for a in c)<=12000]
        samples = rnd.sample(candidates,min(count,len(candidates)))
        for c in sorted(samples):
            want = direct(c,stats)
            got = read_masks(large,c)
            assert got == want, (c, sorted(set(got.items())^set(want.items()))[:10])
            assert read_masks(small,c) == got
            diagonal_check(c,got,targets)
            stats['nontrivial'] += len(got)
            stats['vectors'] += 1
        print(n,'columns',dict(stats),flush=True)
    for c,r,u,v,*_ in EXAMPLES[1:]:
        d = len(c)-2
        got = read_masks(large,c,r0=r,d0=d)
        assert got[r,u,v,d] == d
        diagonal_check(c,got,targets,r0=r)
        print('control',c,r,u,v,d,flush=True)
    # The diagonal interface also supports ten or more columns.
    for n in (10,11,12):
        assert not diagonal.test((2,)*n)['hits']
        for engine in targets:
            assert not diagonal.test((2,)*n, engine=engine)['hits']


if __name__ == '__main__':
    main()
