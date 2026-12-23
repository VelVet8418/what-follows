"""Audit each capacity vector of the two round searches.

By default, check exact coverage and reconcile the published layers and
witnesses. Use --vector or --sample with a local C11 compiler for fresh
searches. Python 3.10+, standard library. SPDX-License-Identifier: MIT
"""

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from itertools import combinations_with_replacement
from pathlib import Path
from tempfile import TemporaryDirectory

from check_round_data import METRICS, RANGES, cases, coverage, read
from diagonal import targeted_engine, test
from rank_grid import bounded_map, compile_grid
from round_grid import RoundScan

FIELDS = "capacities raw prefix fixed two three four five six diagonal"
LAYERS = "grid m lower upper vectors raw prefix fixed two three four five six diagonal"


def parts():
    yield "round-vectors.csv", range(6, 10), 1, 9
    bound = RANGES["diagonal"][10]
    yield "round-10-9.csv", (10,), 1, min(bound, 9)
    for cap in range(10, bound + 1):
        yield f"round-10-{cap}.csv", (10,), cap, cap


def ordered(dimensions, lo, hi):
    for n in dimensions:
        for b in range(lo, min(hi, RANGES["diagonal"][n]) + 1):
            for tail in combinations_with_replacement(range(b, 0, -1), n - 1):
                yield (b, *tail)


def load_vectors(entries):
    expected = defaultdict(list)
    for (c, r, u, v), (d, a, *_) in entries.items():
        expected[c].append((r, u, v, d, a))
    stats = defaultdict(Counter)
    records = {}
    for name, dims, lo, hi in parts():
        size = 0
        for c, row in zip(ordered(dims, lo, hi), read(name, FIELDS), strict=True):
            n, b = len(c), c[0]
            assert c not in records and row["capacities"] == " ".join(map(str, c))
            size += 1
            hits = sorted(expected.get(c, []))
            special = [h for h in hits if h[3] == h[4] == n - 2]
            raw = sum(c) // 2 * sum(c[:3]) ** 2
            assert int(row["raw"]) == raw and int(row["diagonal"]) == len(special)
            stats["diagonal", n, b].update(vectors=1, raw=raw, diagonal=len(special))
            metrics = {}
            if b <= RANGES["rounds"].get(n, 0):
                metrics = {k: int(row[k]) for k in METRICS}
                funnel = [raw, *metrics.values()]
                assert all(x >= y >= 0 for x, y in zip(funnel, funnel[1:]))
                for j, k in enumerate(METRICS[3:], 3):
                    assert metrics[k] == sum(h[4] > j for h in hits)
                stats["rounds", n, b].update(vectors=1, raw=raw, diagonal=len(special), **metrics)
            else:
                assert hits == special and all(row[k] == "" for k in METRICS)
            records[c] = (raw, metrics, hits, special)
        print(name, size, "capacity vectors")
    assert expected.keys() <= records.keys()
    for layer in read("round-grids.csv", LAYERS):
        n, lo, hi = (int(layer[k]) for k in ("m", "lower", "upper"))
        counts = Counter()
        for b in range(lo, hi + 1):
            counts.update(stats.pop((layer["grid"], n, b)))
        assert counts == Counter({k: int(layer[k]) for k in counts})
    assert not stats
    total = sum(v[0] for v in records.values())
    print(
        "PASS",
        len(records),
        "distinct vectors",
        sum(bool(v[1]) for v in records.values()),
        "with both searches",
        total,
        "raw settings in their union",
        flush=True,
    )
    return records


def initialize(lib, cap, power):
    global diagonal, general
    diagonal = targeted_engine(lib, cap, power)
    general = RoundScan(lib, cap, power)


def solve(task):
    c, both = task
    one = test(c, engine=diagonal)
    other = general.run(c) if both else None
    return c, one, other


def repeat(chosen, records, args):
    cap = max(6, max(c[0] for c in chosen))
    with TemporaryDirectory(prefix="wf-rounds-") as tmp:
        lib = compile_grid(Path(tmp), args.cc, cap, args.native, rounds=True)
        with ProcessPoolExecutor(
            max_workers=args.jobs, initializer=initialize, initargs=(lib, cap, args.power)
        ) as pool:
            tasks = ((c, bool(records[c][1])) for c in chosen)
            for c, one, other in bounded_map(pool, solve, tasks, args.jobs):
                raw, metrics, hits, special = records[c]
                assert one == dict(c=c, raw=raw, hits=one["hits"])
                assert sorted(one["hits"]) == special
                if metrics:
                    assert other["c"] == c and other["num"] == dict(vectors=1, raw=raw, **metrics)
                    assert sorted(other["hits"]) == hits
                if len(chosen) == 1:
                    print(c, "raw", raw, metrics, "diagonal", len(special), "witnesses", hits)
    print("PASS recomputed", len(chosen), "vectors")


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--vector", type=int, nargs="+")
    group.add_argument("--sample", type=int, metavar="K")
    parser.add_argument("--layer", nargs=2, type=int, metavar=("COLUMNS", "MAXIMUM"))
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--power", type=int, choices=range(1, 23), default=18)
    parser.add_argument("--cc")
    parser.add_argument("--native", action="store_true")
    args = parser.parse_args()
    if args.jobs < 1 or args.sample is not None and args.sample < 1:
        parser.error("Use positive worker and sample counts.")
    if bool(args.sample) != bool(args.layer):
        parser.error("Use --sample K with --layer COLUMNS MAXIMUM.")
    entries = cases()
    coverage(entries)
    records = load_vectors(entries)
    if args.vector:
        c = tuple(args.vector)
        if c not in records:
            parser.error("Use a nonincreasing capacity vector from the published range.")
        repeat([c], records, args)
    if args.sample:
        n, b = args.layer
        layer = [c for c in records if len(c) == n and c[0] == b]
        if not layer or args.sample > len(layer):
            parser.error("Sample size must fit the chosen nonempty layer.")
        chosen = sorted(layer, key=lambda c: sha256(bytes(c)).digest())[: args.sample]
        repeat(chosen, records, args)


if __name__ == "__main__":
    main()
