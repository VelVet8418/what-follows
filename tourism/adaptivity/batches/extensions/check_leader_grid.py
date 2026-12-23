"""Independent reply partitions for the synthetic largest-column reduction.

Python 3.10+. Use --native to test both C cache modes as well.
SPDX-License-Identifier: MIT
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from itertools import zip_longest
from pathlib import Path
import random
import sys
from tempfile import TemporaryDirectory

from check_partitions import candidates, strategy
from check_rank_three import rows
from rank_grid import Scan, compile_grid


CASES = [
    (9, (9, 5, 4, 3, 2, 1)),
    (10, (12, 5, 4, 3, 2, 2, 1)),
    (11, (9, 6, 5, 5, 2, 2, 2, 1)),
    (15, (11, 5, 4, 4, 3, 3, 2, 2)),
    (11, (6, 5, 5, 3, 3, 2, 2, 1)),
    (11, (6, 5, 5, 3, 3, 2, 2, 1, 1)),
    (13, (9, 7, 7, 6, 3, 2, 2, 1)),
    (17, (15, 8, 6, 4, 2, 2, 1, 1)),
    (17, (16, 8, 6, 4, 2, 2, 1, 1)),
    (17, (17, 8, 6, 4, 2, 2, 1, 1)),
    (22, (20, 10, 8, 5, 2, 2, 1, 1)),
    (9, (1000, 8, 4, 3, 2, 2, 1, 1)),
    (1002, (1000, 6, 4, 3, 2, 2, 1, 1)),
    (10000, (20000, 6, 5, 4, 3, 2, 2, 1)),
    (9, (10, 4, 4, 4, 4, 4, 4, 4)),
]


def shorten(c, r):
    s = sum(c) - r
    limit = sum(c[1:]) + c[3]
    a, b = max(0, r-limit), max(0, s-limit)
    return (c[0]-a-b,) + c[1:], r-a, a, b


def peak(row):
    return sum(sorted(row)[-3:])


def direct(original, total):
    """Compute D, then test cost D+1 via projections of whole rows."""
    c, r, a, b = shorten(original, total)
    assert c == tuple(sorted(c, reverse=True))
    s = sum(c) - r
    top = sum(c[:3])
    width = sum(c[3:])
    data, labels = [], {}
    for x, z in zip_longest(rows(original, total), rows(c, r)):
        assert x == (z[0]+a,) + z[1:]
        y = tuple(w-v for w, v in zip(original, x))
        other = tuple(w-v for w, v in zip(c, z))
        assert y == (other[0]+b,) + other[1:]
        left, right = peak(z), peak(other)
        assert (peak(x), peak(y)) == (left+a, right+b)
        assert r-width <= left <= r and s-width <= right <= s
        key = left, right
        if key not in labels:
            strip = (1 << right) - 1
            labels[key] = sum(strip << (u*top) for u in range(left))
        data.append((bytes(z), labels[key]))
    # The partition checker numbers the thresholds from 1 to top.
    # Nonpositive thresholds in our window give the same test as 1.
    result = {}
    for _, u, v, _, d in candidates(c, r, data):
        if d < 3 or u < r-width or v < s-width:
            continue
        label = strategy(c, data, u, v, d+1)
        us = range(r-width, 2) if u == 1 else (u,)
        vs = range(s-width, 2) if v == 1 else (v,)
        for p in us:
            for q in vs:
                result[d, p, q] = label
    return c, r, result, len(data)


def classify(scan, c, r):
    out = {}
    for _, d, kept, hard, bad in scan.masks(c, r0=r):
        for label, bits in (("fixed", kept ^ hard), ("followup", hard ^ bad), ("gap", bad)):
            for u, v in scan.labels(c, bits, r0=r):
                out[d, u, v] = label
    return out


def compare(normal, plain, records, count):
    a = Scan(normal, 127, 18, tail=40)
    b = Scan(plain, 127, 15, tail=40)
    for c, r, expected in records:
        assert classify(a, c, r) == classify(b, c, r) == expected, (c, r)
    rng = random.Random(9135)
    for _ in range(count):
        n = rng.randrange(6, 9)
        limit = 40 // (n-3)
        tail = tuple(sorted((rng.randint(1, limit) for _ in range(n-1)), reverse=True))
        c = (rng.randint(max(9, tail[0]), 65),) + tail
        r = rng.randint(1, sum(c)-1)
        assert tuple(a.masks(c, r0=r)) == tuple(b.masks(c, r0=r)), (c, r)


def main():
    if not __debug__:
        raise RuntimeError("Checks require assertions")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--native", action="store_true", help="also compare the two C caches")
    ap.add_argument("--cc", help="compiler for --native")
    ap.add_argument("--samples", type=int, default=32)
    args = ap.parse_args()
    if args.native and (sys.maxsize < 2**32 or sys.byteorder != "little"):
        ap.error("Use a 64-bit little-endian platform")
    if args.samples < 0:
        ap.error("--samples must be nonnegative")
    records, total = [], 0
    for r0, original in CASES:
        c, r, result, size = direct(original, r0)
        expected = {(5, 11, 12)} if len(c) == 9 else set()
        if c == (9, 7, 7, 6, 3, 2, 2, 1) and r == 13:
            expected = {(5, 13, 19)}
        if c[1:] == (8, 6, 4, 2, 2, 1, 1) and r == 17:
            expected = set() if c[0] == 16 else {(4, 17, c[0]+2)}
        if c == (20, 10, 8, 5, 2, 2, 1, 1) and r == 22:
            expected = {(4, 22, 22)}
        assert {k for k, v in result.items() if v == "gap"} == expected
        total += size
        records.append((c, r, result))
        print(r, c, size, dict(Counter(result.values())), flush=True)
    print("Rows checked", total, flush=True)
    if args.native:
        with TemporaryDirectory(prefix="wf-replay-") as tmp:
            libs = []
            for plain in (False, True):
                folder = Path(tmp) / str(int(plain))
                folder.mkdir()
                libs.append(compile_grid(folder, args.cc, 8, False, tail=40, plain=plain))
            with ProcessPoolExecutor(max_workers=1) as pool:
                pool.submit(compare, *libs, records, args.samples).result()
        print("C masks agree with partitions. Extra cache comparisons", args.samples)


if __name__ == "__main__":
    main()
