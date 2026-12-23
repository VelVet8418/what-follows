"""Reconstruct the one-vector-per-case selection with the optional C11 filter.

Only the search needs a compiler. See decision_factor.py for direct checks
on every selected ledger. Python 3.10+, standard library.
SPDX-License-Identifier: MIT
"""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import ctypes as ct
import csv
from itertools import combinations_with_replacement
from pathlib import Path
from tempfile import TemporaryDirectory

from check_rounds import ways
from decision_bank import LETTERS, load
from decision_factor import material, versions
from decision_panel import digest
from decision_shift import numbers
from rank_grid import Scan, bounded_map, compile_grid

CAP = 9


def previous():
    signatures, used, unread = set(), set(), set()
    for name in ("decisions.csv", "decision-holdout.csv", "decision-shift.csv"):
        for row in load(name):
            if not int(row.get("panel", 1)):
                continue
            c, r, u, v = numbers(row)
            cols = tuple(LETTERS.index(a) for a in row["known"])
            used.add(c)
            unread.add(tuple(w for i, w in enumerate(c) if i not in cols))
            if int(row["depth"]) >= 4:
                reply = tuple(map(int, row["values"].split()))
                _, _, _, one, two = material(c, r, u, v, cols, reply)
                signatures.update([one, two])
    return used, unread, signatures


def setup(path):
    global engine, query
    engine = Scan(path, CAP, 17)
    query = ct.CDLL(str(path)).first_masks
    query.argtypes = [ct.c_void_p, ct.c_uint64, *([ct.c_uint32] * 5), ct.c_void_p]
    query.restype = None


def pack(values):
    return sum(w << (4 * j) for j, w in enumerate(values))


def margins(free):
    anchored = []
    for i in range(8 - len(free)):
        cap = 1 + int(digest("known-cap", free, i), 16) % CAP
        value = int(digest("known-x", free, i), 16) % (cap + 1)
        anchored.append((cap, value))
    placed = sorted(anchored + [(w, None) for w in free], key=lambda item: -item[0])
    c = tuple(w for w, _ in placed)
    cols = tuple(i for i, (_, a) in enumerate(placed) if a is not None)
    reply = tuple(a for w, a in placed if a is not None)
    return c, cols, reply


def candidates(free):
    c, cols, reply = margins(free)
    x = pack(sorted(reply, reverse=True))
    y = pack(sorted((c[i] - a for i, a in zip(cols, reply)), reverse=True))
    n = len(free)
    bits = type(engine.values[0])
    results = (bits * n)()
    total = sum(free)
    remainders = [r for r in range(1, total) if 80 <= ways(free, r) <= 16000]
    for r in sorted(remainders, key=lambda t: digest("residual", free, t)):
        query(engine.space, pack(free), n, total, r, x, y, results)
        wins = [~int.from_bytes(mask, "little") & ((1 << (3 * CAP) ** 2) - 1) for mask in results]
        seen = multiple = 0
        for w in wins:
            multiple |= seen & w
            seen |= w
        unique = seen & ~multiple
        if not unique:
            continue
        labels = engine.labels(free, unique)
        for u, v in sorted(labels, key=lambda pair: digest("cutoffs", free, r, pair))[:3]:
            item = (c, r + sum(reply), u, v, cols, reply)
            row, graph, simple, a, b = material(*item)
            assert int(row["depth"]) == n - 2 and len(row["optimal"]) == 1
            assert wins[
                [i for i in range(8) if i not in cols].index(LETTERS.index(row["optimal"]))
            ] & (1 << ((u - 1) * 3 * CAP + v - 1))
            if (
                not 16 <= len(graph["nodes"]) <= 240
                or a == b
                or len(simple["nodes"]) >= len(graph["nodes"])
            ):
                continue
            _, prompts = versions(row["id"], graph, simple)
            if len(set(prompts.values())) < 8 or max(map(len, prompts.values())) > 11000:
                continue
            return row, a, b
        # Stop after trying an eligible, nearly even residual split.
        if abs(2 * r - total) <= 2:
            break
    return None


def search(pool, jobs):
    used, unread, signatures = previous()
    print(
        "excluded capacity vectors, hidden vectors, signatures at depth 4+",
        len(used),
        len(unread),
        len(signatures),
        flush=True,
    )
    selected = []
    for n in (7, 6):
        vectors = [
            tuple(reversed(v)) for v in combinations_with_replacement(range(1, CAP + 1), n)
        ]
        vectors = sorted(
            (c for c in vectors if c not in unread and margins(c)[0] not in used),
            key=lambda c: digest("factor-sources", c),
        )
        counts = Counter()
        found = 0
        for free, result in zip(vectors, bounded_map(pool, candidates, vectors, jobs)):
            counts["tried"] += 1
            c = margins(free)[0]
            if not result:
                counts["filter"] += 1
            elif c in used:
                counts["capacity"] += 1
            elif result[1] in signatures or result[2] in signatures:
                counts["signature"] += 1
            else:
                row, a, b = result
                assert numbers(row)[0] == c
                used.add(c)
                unread.add(free)
                signatures.update([a, b])
                selected.append(row)
                found += 1
                counts["selected"] += 1
            if counts["tried"] % 25 == 0 or found == 64:
                print(n, dict(counts), flush=True)
            if found == 64:
                break
        assert found == 64, counts
    return sorted(selected, key=lambda row: row["id"])


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cc")
    p.add_argument("--jobs", type=int, default=1)
    p.add_argument("--export", type=Path)
    args = p.parse_args()
    if args.jobs < 1:
        p.error("Use a positive worker count.")
    with TemporaryDirectory() as tmp:
        lib = compile_grid(Path(tmp), args.cc, CAP, False)
        with ProcessPoolExecutor(args.jobs, initializer=setup, initargs=(lib,)) as pool:
            records = search(pool, args.jobs)
    if args.export:
        with args.export.open("x", encoding="utf8", newline="") as f:
            w = csv.DictWriter(f, fieldnames=list(records[0]), lineterminator="\n")
            w.writeheader()
            w.writerows(records)
    else:
        assert records == load("decision-factor.csv")
    print("PASS", len(records))


if __name__ == "__main__":
    main()
