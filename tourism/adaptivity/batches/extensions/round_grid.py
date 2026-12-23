"""Synthetic rank-three search for the number of rounds needed to attain D.
Python 3.10+, assertions enabled. The C companion includes rank_grid.c.
SPDX-License-Identifier: MIT
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import ctypes as ct
from itertools import combinations_with_replacement
import json
from math import comb
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from rank_grid import Scan, bounded_map, compile_grid

NAMES = ('prefix', 'fixed', 'two', 'three', 'four', 'five', 'six')


class RoundScan(Scan):
    def __init__(self, path, cap, power):
        super().__init__(path, cap, power)
        dll = ct.CDLL(str(path))
        self.rounds = dll.rounds_test
        self.rounds.argtypes = self.test.argtypes
        self.rounds.restype = None
        self.out = ((ct.c_uint64 * ((self.side**2+63)//64)) * 7)()

    def masks(self, c, *, r0=None, d0=None):
        assert 6 <= len(c) <= 9 and self.cap >= max(c) and min(c) >= 1
        assert tuple(sorted(c, reverse=True)) == c and sum(c) <= 127
        packed = sum(w << (4*j) for j, w in enumerate(c))
        total = sum(c)
        n = len(c)
        assert r0 is None or 1 <= r0 <= total//2
        assert d0 is None or 4 <= d0 <= n-2
        for r in range(1, total//2+1) if r0 is None else (r0,):
            seen = 0
            for d in range(4, n-1) if d0 is None else (d0,):
                self.rounds(self.space, packed, n, total, r, d, self.out)
                masks = [int.from_bytes(row, 'little') for row in self.out]
                assert not seen & masks[0]
                assert all((a & b) == b for a, b in zip(masks, masks[1:]))
                assert not any(masks[d:])
                seen |= masks[0]
                yield r, d, masks

    def run(self, c):
        counts = Counter(vectors=1, raw=(sum(c)//2)*sum(c[:3])**2)
        hits = []
        for r, d, masks in self.masks(c):
            counts.update({k:v.bit_count() for k,v in zip(NAMES, masks)})
            for u, v in self.labels(c, masks[3]):
                bit = 1 << ((u-1)*self.side+v-1)
                rounds = next((i for i in range(4, 7) if not masks[i] & bit), 7)
                hits.append((r, u, v, d, rounds))
        assert counts['three'] == len(hits)
        return dict(c=c, num=dict(counts), hits=hits)


def start(path, cap, power):
    global scan
    scan = RoundScan(path, cap, power)


def run(c):
    return scan.run(c)


def main():
    if not __debug__ or sys.byteorder != 'little' or ct.sizeof(ct.c_void_p) != 8:
        raise SystemExit('Use 64-bit little-endian Python with assertions enabled')
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('columns', type=int, choices=range(6, 10))
    ap.add_argument('cap', type=int, choices=range(1, 16))
    ap.add_argument('--cc')
    ap.add_argument('--power', type=int, default=18, choices=range(1, 23))
    ap.add_argument('--jobs', type=int, default=1)
    ap.add_argument('--native', action='store_true')
    ap.add_argument('--layer', action='store_true')
    ap.add_argument('--details', type=Path)
    args = ap.parse_args()
    if args.jobs < 1:
        ap.error('--jobs must be positive')
    n, cap = args.columns, args.cap
    if n*cap > 127:
        ap.error('require columns * cap <= 127')
    maxima = (cap,) if args.layer else range(1, cap+1)
    vectors = ((a,) + tail for a in maxima
               for tail in combinations_with_replacement(range(a, 0, -1), n-1))
    count = comb(cap+n-2, n-1) if args.layer else comb(cap+n-1, n)
    totals = Counter()
    with TemporaryDirectory(prefix='wf-rounds-') as tmp:
        width = max(6, cap)
        path = compile_grid(Path(tmp), args.cc, width, args.native, rounds=True)
        with ProcessPoolExecutor(max_workers=args.jobs, initializer=start,
                                 initargs=(path, width, args.power)) as pool:
            out = args.details.open('x', encoding='utf8') if args.details else None
            try:
                for j, result in enumerate(bounded_map(pool, run, vectors, args.jobs), 1):
                    if out:
                        print(json.dumps(result, separators=(',', ':')), file=out, flush=True)
                    if result['hits'] and not totals['three']:
                        print('First candidate', result['c'], result['hits'][:4], flush=True)
                    totals.update(result['num'])
                    if j % 250 == 0 or j == count:
                        print(j, '/', count, dict(totals), flush=True)
            finally:
                if out:
                    out.close()
    assert totals['vectors'] == count
    print('PASS')


if __name__ == '__main__':
    main()
