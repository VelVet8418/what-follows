"""Synthetic rank-three grids with only the second capacity bounded.

Combine with rank_grid.py and total_grid.py through 8. See LEADER.md.
SPDX-License-Identifier: MIT
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from contextlib import nullcontext
from itertools import combinations_with_replacement
import json
from math import comb
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from rank_grid import Scan, bounded_map, compile_grid


def start(path, width, power):
    global scan
    scan = Scan(path, 127, power, tail=width)


def totals(tail):
    other = sum(tail)
    bound = other + tail[2]
    floor = max(9, tail[0])
    for r in range(floor, bound+1):
        for s in range(max(r, other+floor-r), bound+1):
            yield r, s


def probe(tail):
    other = sum(tail)
    window = (sum(tail[2:]) + 1)**2
    counts = Counter(tails=1, cases=0, raw=0, settings=0, fixed=0, follow=0, hits=0)
    hits = []
    for r, s in totals(tail):
        c = (r+s-other,) + tail
        counts["cases"] += 1
        counts["raw"] += window
        for _, d, kept, hard, bad in scan.masks(c, r0=r):
            counts["settings"] += kept.bit_count()
            counts["fixed"] += kept.bit_count() - hard.bit_count()
            counts["follow"] += hard.bit_count() - bad.bit_count()
            counts["hits"] += bad.bit_count()
            hits.extend((c, r, u, v, d) for u, v in scan.labels(c, bad, r0=r))
    return dict(tail=tail, num=dict(counts), hits=hits)


def tails(n, cap, layer):
    # Larger entries early, so the longest tasks start first.
    for a in range(cap, cap-1 if layer else 0, -1):
        for rest in combinations_with_replacement(range(a, 0, -1), n-2):
            yield (a,) + rest


def main():
    if not __debug__ or sys.byteorder != "little" or sys.maxsize < 2**32:
        raise SystemExit("Use 64-bit little-endian Python with assertions enabled")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("columns", type=int, choices=range(6, 9))
    ap.add_argument("cap", type=int, choices=range(1, 14))
    ap.add_argument("--cc", help="path to C11 compiler")
    ap.add_argument("--native", action="store_true")
    ap.add_argument("--power", type=int, default=20, choices=range(1, 23))
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--plain", action="store_true", help="disable partial-state clipping")
    ap.add_argument("--layer", action="store_true", help="require second capacity equal to cap")
    ap.add_argument("--shards", type=int, default=1)
    ap.add_argument("--index", type=int, default=0, help="zero-based shard index")
    ap.add_argument("--details", type=Path, help="create a JSON lines file, one record per tail")
    args = ap.parse_args()
    if args.jobs < 1 or not 0 <= args.index < args.shards:
        ap.error("need jobs > 0 and 0 <= index < shards")
    n, cap = args.columns, args.cap
    width = (n-3)*cap
    if width > 40:
        ap.error("the sum of the smallest n-3 capacities must fit the 40-unit cache window")
    vectors = list(tails(n, cap, args.layer))
    expected = comb(cap+n-3, n-2) if args.layer else comb(cap+n-2, n-1)
    assert len(vectors) == len(set(vectors)) == expected
    vectors = vectors[args.index::args.shards]
    counts = Counter()
    with TemporaryDirectory(prefix="wf-leader-") as tmp:
        lib = compile_grid(Path(tmp), args.cc, 8, args.native, tail=width, plain=args.plain)
        with (args.details.open("x", encoding="utf8") if args.details else nullcontext()) as file:
            with ProcessPoolExecutor(max_workers=args.jobs, initializer=start,
                                     initargs=(lib, width, args.power)) as pool:
                for j, result in enumerate(bounded_map(pool, probe, vectors, args.jobs), 1):
                    counts.update(result["num"])
                    if file:
                        print(json.dumps(result, separators=(",", ":")), file=file, flush=True)
                    for hit in result["hits"]:
                        print("Candidate (c, R, U, V, D)", hit, flush=True)
                    if j % 10 == 0 or j <= 3:
                        print(j, "/", len(vectors), dict(counts), flush=True)
    assert counts["tails"] == len(vectors)
    assert counts["settings"] == counts["fixed"] + counts["follow"] + counts["hits"]
    print("Complete", n, cap, args.index, "/", args.shards, dict(counts))


if __name__ == "__main__":
    main()
