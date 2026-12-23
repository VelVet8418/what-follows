"""Search for synthetic instances with D = minimum rounds = m-2.

Python 3.10+, standard library and a C11 compiler. See ROUND_GRIDS.md.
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

from rank_grid import bounded_map, compile_grid, Scan


def setup(path, cap, power):
    global scan, diag
    scan = Scan(path, cap, power)
    diag = ct.CDLL(str(path)).diagonal
    diag.argtypes = scan.test.argtypes[:5]+[ct.c_void_p]
    diag.restype = None


def test(c, r0=None):
    """Return all diagonal hits. The optional r0 is for the control tests."""
    n, total = len(c), sum(c)
    hits = []
    assert 6 <= n <= 12 and 1 <= min(c) <= max(c) <= scan.cap <= 15
    assert total <= 127 and tuple(sorted(c, reverse=True)) == c
    assert r0 is None or 1 <= r0 <= total//2
    # Two unread unit positions have a known multiset in both rows.
    if c[-2] > 1:
        packed = sum(w << (4*j) for j, w in enumerate(c))
        for r in range(1, total//2+1) if r0 is None else (r0,):
            diag(scan.space, packed, n, total, r, scan.values)
            mask = int.from_bytes(scan.values[0], 'little')
            for u, v in scan.labels(c, mask):
                hits.append((r, u, v, n-2, n-2))
    count = total//2 if r0 is None else 1
    return dict(c=c, raw=count*sum(c[:3])**2, hits=hits)


def resume(path, vectors, totals):
    """Check the completed prefix of a trusted local run before appending."""
    with path.open(encoding='utf8') as stream:
        for line in stream:
            result = json.loads(line)
            c = next(vectors)
            assert line.endswith('\n') and tuple(result['c']) == c
            assert result['raw'] == sum(c)//2*sum(c[:3])**2
            totals.update(vectors=1, raw=result['raw'], hits=len(result['hits']))
    print('Resuming', dict(totals), flush=True)


def main():
    if not __debug__ or sys.byteorder != 'little' or ct.sizeof(ct.c_void_p) != 8:
        raise SystemExit('Use 64-bit little-endian Python with assertions enabled.')
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('columns', type=int, choices=range(6, 13))
    ap.add_argument('cap', type=int, choices=range(1, 16))
    ap.add_argument('--cc')
    ap.add_argument('--jobs', type=int, default=2)
    ap.add_argument('--power', type=int, default=19, choices=range(1, 23))
    ap.add_argument('--layer', action='store_true')
    ap.add_argument('--native', action='store_true')
    ap.add_argument('--details', type=Path, required=True)
    ap.add_argument('--resume', action='store_true')
    args = ap.parse_args()
    n, cap = args.columns, args.cap
    if args.jobs <= 0 or n*cap > 127:
        ap.error('Require positive worker count and columns * cap <= 127.')
    maxima = (cap,) if args.layer else range(1, cap+1)
    count = comb(cap+n-2, n-1) if args.layer else comb(cap+n-1, n)
    vectors = ((a,)+tail for a in maxima
               for tail in combinations_with_replacement(range(a, 0, -1), n-1))
    totals = Counter()
    if args.resume and args.details.exists():
        resume(args.details, vectors, totals)
    with TemporaryDirectory(prefix='wf-diagonal-') as tmp:
        width = max(6, cap)
        path = compile_grid(Path(tmp), args.cc, width, args.native, rounds=True)
        with ProcessPoolExecutor(max_workers=args.jobs, initializer=setup,
                                 initargs=(path, width, args.power)) as pool:
            with args.details.open('a' if args.resume else 'x', encoding='utf8') as out:
                results = bounded_map(pool, test, vectors, args.jobs)
                for j, res in enumerate(results, 1+totals['vectors']):
                    print(json.dumps(res, separators=(',', ':')), file=out, flush=True)
                    if res['hits']:
                        print('Candidate', res, flush=True)
                    totals.update(vectors=1, raw=res['raw'], hits=len(res['hits']))
                    if j % 250 == 0 or j == count:
                        print(j, '/', count, dict(totals), flush=True)
    assert totals['vectors'] == count
    print('PASS')


if __name__ == '__main__':
    main()
