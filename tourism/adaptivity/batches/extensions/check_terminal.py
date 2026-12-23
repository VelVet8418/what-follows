"""Audit the terminal formulas by enumerating all hidden allocations.

Requires Python 3.10+ and a local C11 compiler. No stored search results
are read. See TERMINAL.md for the local state space.
SPDX-License-Identifier: MIT
"""

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
import ctypes as ct
from itertools import combinations_with_replacement
from math import comb, prod
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from rank_grid import Scan, compile_grid


def initialize(path, cap):
    global grid, run
    grid = Scan(path, cap, 2)
    dll = ct.CDLL(str(path))
    dll.rectangles.argtypes = [ct.c_void_p]
    dll.rectangles.restype = ct.c_int
    assert dll.rectangles(grid.space) == 1
    run = dll.compare_all
    run.argtypes = [ct.c_void_p, *([ct.c_uint32] * 4), ct.POINTER(ct.c_uint64)]
    run.restype = ct.c_int


def compare(request):
    sample, start, step = request
    stats = (ct.c_uint64 * 10)()
    if run(grid.space, grid.cap, sample, start, step, stats) != 1:
        raise AssertionError(("c,r,x,y,word,expected,observed", list(stats[3:])))
    return tuple(stats[:3])


def expected(cap):
    """Two known triples are chosen independently, with zeros and ties allowed."""
    per_pair = comb(cap + 3, 3) ** 2
    counts = []
    visits = 0
    for n in (2, 3):
        choices = list(combinations_with_replacement(range(1, cap + 1), n))
        counts.append(per_pair * sum(1 + sum(c) for c in choices))
        visits += per_pair * sum(prod(1 + w for w in c) for c in choices)
    return (*counts, visits)


def verify(args):
    sample, cap = args.sample, args.cap
    workers = 1 if sample else args.jobs
    parts = 1 if sample else min(comb(cap + 3, 3), max(4 * workers, 2 * cap))
    totals = (0, 0, 0)
    with TemporaryDirectory(prefix="wf-terminal-") as tmp:
        lib = compile_grid(Path(tmp), args.cc, cap, args.native, terminal_test=True)
        with ProcessPoolExecutor(
            max_workers=workers, initializer=initialize, initargs=(lib, cap)
        ) as pool:
            tasks = [pool.submit(compare, (sample, i, parts)) for i in range(parts)]
            for j, finished in enumerate(as_completed(tasks), 1):
                totals = tuple(x + y for x, y in zip(totals, finished.result(), strict=True))
                if parts > 1:
                    print("segments", j, "of", parts, "states", sum(totals[:2]), flush=True)
    if sample:
        assert totals[:2] == ((sample + 1) // 2, sample // 2)
    else:
        assert totals == expected(cap)
    print(
        "PASS",
        "sample" if sample else "exhaustive",
        "cap",
        cap,
        "two",
        totals[0],
        "three",
        totals[1],
        "allocations",
        totals[2],
        "threshold comparisons",
        sum(totals[:2]) * (3 * cap) ** 2,
        flush=True,
    )


def main():
    if not __debug__ or sys.byteorder != "little" or ct.sizeof(ct.c_void_p) != 8:
        raise SystemExit("Use 64-bit little-endian Python with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cap", type=int, choices=range(6, 16))
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument(
        "--sample", type=int, default=0, help="fixed-seed test instead of full coverage"
    )
    parser.add_argument("--cc", help="path to C11 compiler")
    parser.add_argument("--native", action="store_true")
    args = parser.parse_args()
    if args.jobs < 1 or not 0 <= args.sample < 2**32:
        parser.error("Use a positive worker count and a sample size from 0 to 2^32-1.")
    verify(args)


if __name__ == "__main__":
    main()
