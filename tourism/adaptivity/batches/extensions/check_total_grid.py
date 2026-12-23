"""Cross-check the capacity reduction and fixed-total search on synthetic cases.

Python alone replays whole rows and their reply partitions. Use --native
to compare the two C cache modes as well. See EIGHT.md for details.
SPDX-License-Identifier: MIT
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from itertools import groupby, zip_longest
from pathlib import Path
import random
import sys
from tempfile import TemporaryDirectory

from check_partitions import candidates, strategy
from check_rank_three import rows
from rank_grid import Scan, compile_grid


CASES = [
    (5, (8, 6, 4, 4, 2, 2, 1, 1)),
    (6, (13, 8, 8, 7, 6, 5, 4, 1)),
    (6, (8, 7, 4, 4, 2, 2, 1, 1)),
    (7, (11, 10, 10, 9, 5, 4, 2, 1)),
    (8, (15, 9, 9, 8, 5, 4, 3, 3)),
    (8, (1000, 53, 50, 48, 47, 14, 4, 1)),
    (8, (1000, 1000, 1000, 1000, 2, 1, 1, 1)),
    (11, (6, 5, 5, 3, 3, 2, 2, 1)),
    (11, (6, 5, 5, 3, 3, 2, 2, 1, 1)),
    (13, (9, 7, 7, 6, 3, 2, 2, 1)),
]


def clip(c, r):
    b = c[2]
    return tuple(max(min(r, w), min(w - max(0, b - 2*r), min(b, 2*r) + r))
                 for w in c)


def peak(row):
    return sum(sorted(row)[-3:])


def direct(c, r):
    reduced = clip(c, r)
    assert reduced == tuple(sorted(reduced, reverse=True))
    assert min(reduced) > 0 and reduced[2] <= 2*r and reduced[0] <= reduced[2] + r
    top = sum(reduced[:3])
    assert top > r
    # Only encode the threshold window in the fixed-total grid.
    masks, data = {}, []
    for x, z in zip_longest(rows(c, r), rows(reduced, r)):
        assert x == z
        full = peak(w - v for w, v in zip(c, x))
        second = peak(w - v for w, v in zip(reduced, z))
        assert sum(c[:3]) - full == top - second
        first = peak(x)
        key = first, second
        if key not in masks:
            band = ((1 << (second - (top-r) + 1)) - 1) << (top-r-1)
            masks[key] = sum(band << ((u-1)*top) for u in range(min(3, r), first+1))
        data.append((bytes(x), masks[key]))
    result = {}
    for _, u, v, _, d in candidates(reduced, r, data):
        if d >= 3:
            result[d, u, v] = strategy(reduced, data, u, v, d+1)
    return reduced, result, len(data)


def classify(scan, c):
    out = {}
    for _, d, kept, hard, bad in scan.masks(c):
        for label, bits in (("fixed", kept ^ hard), ("followup", hard ^ bad), ("gap", bad)):
            for u, v in scan.labels(c, bits):
                out[d, u, v] = label
    return out


def compare_c(normal, plain, r, cases, count):
    a = Scan(normal, 3*r, 18, total=r)
    b = Scan(plain, 3*r, 15, total=r)
    for c, expected in cases:
        assert classify(a, c) == classify(b, c) == expected, (r, c)
    rng = random.Random(8200 + r)
    for _ in range(count):
        n = rng.randrange(6, 10)
        raw = tuple(sorted((rng.randint(1, 4*r) for _ in range(n)), reverse=True))
        c = clip(raw, r)
        if sum(c) >= r:
            assert tuple(a.masks(c)) == tuple(b.masks(c)), (r, c)


def main():
    if not __debug__:
        raise RuntimeError("Checks require assertions")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--native", action="store_true", help="also compare the plain and clipped C caches")
    ap.add_argument("--cc", help="C11 compiler for --native")
    ap.add_argument("--samples", type=int, default=32)
    args = ap.parse_args()
    if args.native and (sys.maxsize < 2**32 or sys.byteorder != "little"):
        ap.error("Use a 64-bit little-endian platform")
    if args.samples < 0:
        ap.error("--samples must be nonnegative")
    rows_checked = 0
    for r, group in groupby(CASES, key=lambda case: case[0]):
        records = []
        for _, c in group:
            reduced, result, size = direct(c, r)
            rows_checked += size
            expected = {(5, 11, 12)} if len(c) == 9 else set()
            if c == (9, 7, 7, 6, 3, 2, 2, 1) and r == 13:
                expected = {(5, 13, 19)}
            assert {k for k, v in result.items() if v == "gap"} == expected
            records.append((reduced, result))
            print(r, reduced, size, dict(Counter(result.values())), flush=True)
        if args.native:
            with TemporaryDirectory(prefix="wf-compare-") as tmp:
                libs = []
                for plain in (False, True):
                    folder = Path(tmp) / str(int(plain))
                    folder.mkdir()
                    libs.append(compile_grid(folder, args.cc, 8, False, total=r, plain=plain))
                with ProcessPoolExecutor(max_workers=1) as pool:
                    pool.submit(compare_c, *libs, r, records, args.samples).result()
                print("C masks agree with partitions. Extra cache comparisons", args.samples)
    print("Rows checked", rows_checked)


if __name__ == "__main__":
    main()
