"""Check the per-vector records from the bounded capacity searches.

The default checks enumeration, arithmetic, filter counts and overlap with
the direct witnesses. Use --sample K with a C11 compiler to rerun selected
vectors, or --details to match every record of a regenerated layer.
Python 3.10+, standard library. SPDX-License-Identifier: MIT
"""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import csv
from hashlib import sha256
from itertools import combinations_with_replacement
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_release import LIMITS, read
from rank_grid import bounded_map, compile_grid, run, start

DATA = Path(__file__).resolve().parent / "data" / "capacity"
NAMES = ("raw", "settings", "fixed", "follow", "hits")


def expected(n, lo, hi):
    for a in range(lo, hi + 1):
        for rest in combinations_with_replacement(range(a, 0, -1), n - 1):
            yield (a,) + rest


def load_layer(layer, witnesses):
    n, lo, hi = (int(layer[k]) for k in ("m", "lower", "upper"))
    path = DATA / f"c{n}-{hi}.csv"
    counts = Counter()
    records = {}
    with path.open(encoding="utf8", newline="") as f:
        reader = csv.DictReader(f)
        assert reader.fieldnames == ["capacities", *NAMES]
        for c, row in zip(expected(n, lo, hi), reader, strict=True):
            assert None not in row and tuple(map(int, row["capacities"].split())) == c
            num = {k: int(row[k]) for k in NAMES}
            assert min(num.values()) >= 0
            assert num["raw"] == sum(c) // 2 * sum(c[:3]) ** 2
            assert num["raw"] >= num["settings"] == num["fixed"] + num["follow"] + num["hits"]
            hits = sorted(witnesses.get(c, []))
            assert len(hits) == num["hits"]
            records[c] = dict(vectors=1, **num), hits
            counts.update(num)
    assert len(records) == int(layer["vectors"])
    assert all(counts[k] == int(layer[k]) for k in NAMES)
    return records


def match(result, records):
    c = tuple(result["c"])
    num, hits = records.pop(c)
    assert result["num"] == num and sorted(map(tuple, result["hits"])) == hits, c


def choose(records, count):
    """Take a difficult vector, then a deterministic sample by digest."""
    priority = lambda c: sha256(bytes(c)).digest()
    hard = min(records, key=lambda c: (-records[c][0]["follow"], c))
    chosen = [hard] + sorted((c for c in records if c != hard), key=priority)[: count - 1]
    assert len(chosen) == min(len(records), count)
    return {c: records[c] for c in chosen}


def replay(records, cap, args):
    size = len(records)
    with TemporaryDirectory() as tmp:
        width = max(6, cap)
        lib = compile_grid(Path(tmp), args.cc, width, args.native, terminal=args.terminal)
        with ProcessPoolExecutor(
            max_workers=args.jobs, initializer=start, initargs=(lib, width, args.power)
        ) as pool:
            for result in bounded_map(pool, run, sorted(records), args.jobs):
                match(result, records)
    assert not records
    method = "terminal formulas" if args.terminal else "the reference recurrence"
    print("recomputed", size, "vectors with", method, flush=True)


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--layer", type=int, nargs=2, metavar=("M", "UPPER"))
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--sample", type=int, metavar="K")
    group.add_argument("--vector", type=int, nargs="+", metavar="CAPACITY")
    group.add_argument("--details", type=Path, help="Compare one complete JSONL layer.")
    parser.add_argument("--cc")
    parser.add_argument("--native", action="store_true")
    parser.add_argument("--terminal", action="store_true", help="use terminal formulas")
    parser.add_argument("--power", type=int, default=19, choices=range(1, 23))
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    if args.jobs < 1 or (args.sample is not None and args.sample < 1):
        parser.error("Use positive worker and sample counts.")
    if args.terminal and not (args.sample or args.vector):
        parser.error("--terminal requires --sample or --vector.")
    if args.details and not args.layer:
        parser.error("Select the corresponding --layer M UPPER.")
    if args.vector and (args.layer or sorted(args.vector, reverse=True) != args.vector):
        parser.error("Use a descending --vector without --layer.")
    witnesses = {}
    for row in read("two-extra.csv"):
        c = tuple(map(int, row["capacities"].split()))
        witnesses.setdefault(c, []).append(tuple(int(row[k]) for k in ("R", "U", "V", "D")))
    bounds = {}
    totals = Counter()
    for layer in read("ranges.csv"):
        if layer["grid"] != "capacity":
            continue
        m, lo, hi = (int(layer[k]) for k in ("m", "lower", "upper"))
        assert lo == bounds.get(m, 0) + 1
        bounds[m] = hi
        if args.layer and [m, hi] != args.layer:
            continue
        if args.vector and (m != len(args.vector) or not lo <= args.vector[0] <= hi):
            continue
        records = load_layer(layer, witnesses)
        strong = [c for c, (num, _) in records.items() if num["follow"] or num["hits"]]
        totals.update(files=1, vectors=len(records), need_second=len(strong))
        print(
            m,
            lo,
            hi,
            len(records),
            "vectors",
            len(strong),
            "with at least one retained setting beyond fixed lists",
            flush=True,
        )
        if args.details:
            with args.details.open(encoding="utf8") as f:
                for line in f:
                    match(json.loads(line), records)
            assert not records
        if args.sample:
            replay(choose(records, args.sample), hi, args)
        if args.vector:
            key = tuple(args.vector)
            if key not in records:
                parser.error("Vector outside the published positive capacity ranges.")
            print(key, records[key])
            replay({key: records[key]}, hi, args)
    assert bounds == LIMITS["capacity"]
    if totals["files"] == 0:
        parser.error("No matching layer in ranges.csv.")
    print("PASS", dict(totals))


if __name__ == "__main__":
    main()
