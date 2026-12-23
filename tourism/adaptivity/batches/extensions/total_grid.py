"""Unbounded capacities, fixed smaller row total, two rank-three tests.

Run total_grid.py 8 6 for all positive normalized eight-column vectors
at R=6. The second threshold is measured relative to the top capacity
sum. See EIGHT.md for the reduction. All examples are synthetic.
SPDX-License-Identifier: MIT
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import ctypes as ct
from itertools import combinations_with_replacement, islice
from math import comb
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from rank_grid import Scan, bounded_map, compile_grid


def chunks(n, r):
    for b in range(1, 2*r + 1):
        tails = combinations_with_replacement(range(b, 0, -1), n-3)
        while block := tuple(islice(tails, 192)):
            yield b, block


def start(path, r, power):
    global scan
    scan = Scan(path, 3*r, power, total=r)


def run(chunk):
    b, tails = chunk
    r = scan.total
    counts, hits = Counter(), []
    heads = [(a, z, b) for z, a in combinations_with_replacement(range(b, b+r+1), 2)]
    for tail in tails:
        for head in heads:
            c = head + tail
            counts["vectors"] += 1
            if sum(c) < r:
                counts["empty"] += 1
                continue
            for _, d, kept, hard, bad in scan.masks(c):
                counts["settings"] += kept.bit_count()
                counts["fixed"] += kept.bit_count() - hard.bit_count()
                counts["follow"] += hard.bit_count() - bad.bit_count()
                counts["hits"] += bad.bit_count()
                if hard:
                    counts[f"hard_D{d}"] += hard.bit_count()
                hits.extend((c, r, u, v, d) for u, v in scan.labels(c, bad))
    return counts, hits


def main():
    if not __debug__ or sys.byteorder != "little" or ct.sizeof(ct.c_void_p) != 8:
        raise SystemExit("Use 64-bit little-endian Python with assertions enabled")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("columns", type=int, choices=range(6, 10))
    ap.add_argument("total", type=int, choices=range(1, 16))
    ap.add_argument("--cc", help="path to C11 compiler")
    ap.add_argument("--native", action="store_true")
    ap.add_argument("--plain", action="store_true", help="disable partial-state clipping")
    ap.add_argument("--power", type=int, default=20, choices=range(1, 23))
    ap.add_argument("--jobs", type=int, default=1)
    args = ap.parse_args()
    if args.jobs < 1:
        ap.error("--jobs must be positive")
    n, r = args.columns, args.total
    expected = comb(r+2, 2) * comb(2*r+n-3, n-2)
    totals = Counter()
    with TemporaryDirectory(prefix="wf-slice-") as tmp:
        library = compile_grid(Path(tmp), args.cc, 8, args.native, total=r, plain=args.plain)
        with ProcessPoolExecutor(max_workers=args.jobs, initializer=start,
                                 initargs=(library, r, args.power)) as pool:
            results = bounded_map(pool, run, chunks(n, r), args.jobs)
            for index, (counts, hits) in enumerate(results, 1):
                totals.update(counts)
                for hit in hits:
                    print("Candidate (c, R, U, V, D)", hit, flush=True)
                if index % 10 == 0:
                    print(totals["vectors"], "/", expected, dict(totals), flush=True)
    assert totals["vectors"] == expected
    assert totals["settings"] == totals["fixed"] + totals["follow"] + totals["hits"]
    raw = (expected - totals["empty"]) * (r - min(3, r) + 1) * (r + 1)
    print("Complete", n, r, "raw", raw, dict(totals))


if __name__ == "__main__":
    main()
