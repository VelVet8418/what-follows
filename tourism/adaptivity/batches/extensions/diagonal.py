"""Search for synthetic instances with D = minimum rounds = m-2.

Python 3.10+, standard library and a C11 compiler. See ROUND_GRIDS.md.
SPDX-License-Identifier: MIT
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import ctypes as ct
from itertools import combinations_with_replacement, islice
import json
from math import comb
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from rank_grid import bounded_map, compile_grid, Scan


def targeted_engine(path, cap, power):
    """Keep the prefix-mask cache and the per-threshold cache separate."""
    grid = Scan(path, cap, min(16, power))
    dll = ct.CDLL(str(path))
    u, i, p = ct.c_uint64, ct.c_uint32, ct.c_void_p
    dll.focus_bytes.argtypes, dll.focus_bytes.restype = [i], u
    dll.prepare.argtypes, dll.prepare.restype = [p, i], None
    dll.mixed_scan.argtypes, dll.mixed_scan.restype = [p, p, u, i, i, i, p, p], None
    cache = ct.create_string_buffer(dll.focus_bytes(power))
    dll.prepare(cache, power)
    stats = (u*4)()

    def scan_pair(space, packed, n, total, r, values):
        dll.mixed_scan(space, cache, packed, n, total, r, values, stats)

    return grid, scan_pair


def setup(path, cap, power, targeted=False):
    global scan, diag
    if targeted:
        scan, diag = targeted_engine(path, cap, power)
        return
    scan = Scan(path, cap, power)
    diag = ct.CDLL(str(path)).diagonal
    diag.argtypes = scan.test.argtypes[:5]+[ct.c_void_p]
    diag.restype = None


def test(c, r0=None, engine=None):
    """Return all diagonal hits. The optional r0 is for the control tests."""
    grid, run = (scan, diag) if engine is None else engine
    n, total = len(c), sum(c)
    hits = []
    assert 6 <= n <= 12 and 1 <= min(c) <= max(c) <= grid.cap <= 15
    assert total <= 127 and tuple(sorted(c, reverse=True)) == c
    assert r0 is None or 1 <= r0 <= total//2
    # Two unread unit positions have a known multiset in both rows.
    if c[-2] > 1:
        packed = sum(w << (4*j) for j, w in enumerate(c))
        for r in range(1, total//2+1) if r0 is None else (r0,):
            run(grid.space, packed, n, total, r, grid.values)
            mask = int.from_bytes(grid.values[0], 'little')
            for u, v in grid.labels(c, mask):
                assert max(u, v) <= sum(c[:3])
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
    ap.add_argument('--targeted', action='store_true',
                    help='after the fixed-prefix filter, test each cutoff pair separately')
    ap.add_argument('--start', type=int, default=0, help='first vector index, starting at zero')
    ap.add_argument('--end', type=int, help='exclusive end of the vector interval')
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
    end = count if args.end is None else args.end
    if not 0 <= args.start < end <= count:
        ap.error('Require a nonempty interval within the capacity grid.')
    vectors = islice(vectors, args.start, end)
    count = end-args.start
    totals = Counter()
    if args.resume and args.details.exists():
        resume(args.details, vectors, totals)
    with TemporaryDirectory(prefix='wf-diagonal-') as tmp:
        width = max(6, cap)
        path = compile_grid(Path(tmp), args.cc, width, args.native, rounds=True)
        with ProcessPoolExecutor(max_workers=args.jobs, initializer=setup,
                                 initargs=(path, width, args.power, args.targeted)) as pool:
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
