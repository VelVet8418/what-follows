"""Finite search for a two-question gap with two rank-three tests.

Python 3.10+, standard library and a local C11 compiler. All instances are
synthetic. Build the companion rank_grid.c in a temporary directory.
SPDX-License-Identifier: MIT
"""
import argparse
from collections import Counter, deque
from concurrent.futures import ProcessPoolExecutor
import ctypes as ct
from itertools import combinations_with_replacement, islice
import json
from math import comb
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


def bounded_map(pool, function, items, jobs):
    """Keep a bounded number of requests in flight, in input order."""
    items = iter(items)
    queue = deque(pool.submit(function, item) for item in islice(items, 3*jobs))
    for item in items:
        yield queue.popleft().result()
        queue.append(pool.submit(function, item))
    for future in queue:
        yield future.result()


def compile_grid(folder, compiler, cap, native, *, total=0, plain=False, tail=0, rounds=False,
                 terminal=False, terminal_test=False):
    source = Path(__file__).resolve().with_suffix(".c")
    if (terminal or terminal_test) and (tail or total or rounds):
        raise ValueError("Terminal formulas apply to the bounded-capacity search only")
    if terminal_test:
        if terminal:
            raise ValueError("Choose a search or a test build")
        source = source.with_name("terminal_test.c")
    if rounds:
        if tail or total:
            raise ValueError("Round search requires bounded capacities")
        source = source.with_name("round_grid.c")
    windows = sys.platform == "win32"
    cc = shutil.which(compiler or ("clang" if windows else "cc"))
    if not cc:
        raise SystemExit("Supply a C compiler with --cc (Clang and LLD on Windows)")
    flags = ["-std=c11", "-Wall", "-Wextra", "-O3", f"-DCAP={cap}"]
    if tail:
        flags.append(f"-DTAIL={tail}")
    if total:
        flags.append(f"-DTOTAL={total}")
    if plain:
        flags.append("-DPLAIN_KEYS")
    if terminal:
        flags.append("-DWF_TERMINAL")
    if native:
        flags.append("-march=native")
    if windows:
        linker = Path(cc).with_name("lld.exe")
        if not linker.is_file():
            raise SystemExit("Expected lld.exe next to clang.exe")
        lib = folder / "grid.dll"
        obj = folder / "grid.obj"
        subprocess.run([cc, "--target=x86_64-pc-windows-msvc", "-ffreestanding",
                        "-fno-stack-protector", *flags, "-c", source, "-o", obj], check=True)
        subprocess.run([linker, "-flavor", "link", "/dll", "/noentry", "/nodefaultlib",
                        "/out:" + str(lib), obj], check=True)
    else:
        lib = folder / "grid.so"
        link = "-dynamiclib" if sys.platform == "darwin" else "-shared"
        subprocess.run([cc, *flags, "-fPIC", link, source, "-o", lib], check=True)
    return lib


class Scan:
    def __init__(self, path, cap, power, *, total=0, tail=0):
        self.tail = tail
        self.cap = cap
        self.total = total
        self.side = tail + 1 if tail else (total + 1 if total else 3 * cap)
        height = total - min(3, total) + 1 if total else self.side
        words = (height * self.side + 63) // 64
        u, i, p = ct.c_uint64, ct.c_uint32, ct.c_void_p
        dll = ct.CDLL(str(path))
        dll.storage.argtypes, dll.storage.restype = [i], u
        dll.init.argtypes, dll.init.restype = [p, i], None
        dll.test.argtypes, dll.test.restype = [p, u, i, i, i, i, p], None
        slots = 1 << power
        self.space = ct.create_string_buffer(dll.storage(slots))
        dll.init(self.space, slots)
        self.test = dll.test
        self.values = ((u * words) * 3)()

    def masks(self, c, *, r0=None):
        assert 6 <= len(c) <= 9 and self.cap >= max(c) and min(c) >= 1
        assert tuple(sorted(c, reverse=True)) == c
        if self.tail:
            assert sum(c[3:]) <= self.tail and r0 is not None
            assert max(c) <= 127 and 0 < r0 <= 127 and 0 < sum(c)-r0 <= 127
        else:
            assert r0 is None
        width = 7 if self.tail else (6 if self.total else 4)
        packed = sum(w << (width * j) for j, w in enumerate(c))
        total = sum(c)
        assert total >= self.total
        rows = (r0,) if self.tail else (self.total,) if self.total else range(1, total // 2 + 1)
        band = -1
        if self.tail:
            # All thresholds below the total minus the sum of the
            # smallest n-3 capacities are redundant for that row.
            span = sum(c[3:]) + 1
            start = self.side - span
            band = sum(((1 << span) - 1) << (u * self.side + start)
                       for u in range(start, self.side))
        for r in rows:
            seen = 0
            for d in range(3, len(c) - 2):
                self.test(self.space, packed, len(c), total, r, d, self.values)
                kept, hard, bad = (int.from_bytes(row, "little") & band for row in self.values)
                assert bad | hard == hard and kept | hard == kept
                assert not kept & seen
                seen |= kept
                yield r, d, kept, hard, bad

    def labels(self, c, mask, *, r0=None):
        first = min(self.total, 3) if self.total else 1
        second = sum(c[:3]) - self.total if self.total else 1
        if self.tail:
            first, second = r0 - self.tail, sum(c) - r0 - self.tail
        while mask:
            bit = mask & -mask
            u, v = divmod(bit.bit_length() - 1, self.side)
            yield first + u, second + v
            mask ^= bit

    def run(self, c):
        assert not self.total and not self.tail
        counts = Counter(vectors=1, raw=(sum(c) // 2) * sum(c[:3])**2)
        hits = []
        for r, d, kept, hard, bad in self.masks(c):
            counts["settings"] += kept.bit_count()
            counts["fixed"] += kept.bit_count() - hard.bit_count()
            counts["follow"] += hard.bit_count() - bad.bit_count()
            counts["hits"] += bad.bit_count()
            hits.extend((r, u, v, d) for u, v in self.labels(c, bad))
        return dict(c=c, num=dict(counts), hits=hits)


def start(path, cap, power):
    # Each worker owns a fresh cache. The parent never loads the DLL, so
    # Windows can release the temporary files when the workers exit.
    global scan
    scan = Scan(path, cap, power)


def run(c):
    return scan.run(c)


def compare(result):
    """Recompute one vector with the Python recurrence and transfer test."""
    from search_two import tight, try_batches
    c = result["c"]
    counts, hits = Counter(), []
    for p in range(5, len(c)):
        for r, u, v, d in tight(c, p, loss=2, report_depth=True):
            if d <= 2:
                continue
            counts["settings"] += 1
            first = try_batches(c, r, u, v, d + 1)
            if first is None:
                counts["hits"] += 1
                hits.append((r, u, v, d))
            else:
                counts["follow" if first else "fixed"] += 1
    assert all(result["num"][k] == counts[k] for k in ("settings", "fixed", "follow", "hits"))
    assert sorted(hits) == sorted(result["hits"])
    print("Python and C agree", c, dict(counts), flush=True)


def check_controls(pool, cross, width):
    equality = (9, 7, 7, 6, 3, 2, 2, 1)
    cases = [(6, 5, 5, 3, 3, 2, 2, 1, 1), (6, 5, 5, 3, 3, 2, 2, 1)]
    if cross:
        cases += [(7, 5, 5, 3, 3, 2, 2, 1), (8, 5, 5, 3, 3, 2, 2, 1),
                  (7, 6, 5, 4, 3, 2, 1, 1), (7, 7, 7, 6, 6, 4, 4, 3),
                  (8, 6, 6, 5, 5, 3, 3, 1), (8, 7, 6, 5, 4, 3, 3, 1)]
    if width >= 9:
        cases.append(equality)
    for result in pool.map(run, cases):
        expected = [(11, 11, 12, 5)] if len(result["c"]) == 9 else []
        if result["c"] == equality:
            expected = [(13, 13, 19, 5)]
        assert result["hits"] == expected, result
        if cross:
            compare(result)
    print("Controls passed.", len(cases), "vectors. Nine-column hit (11, 11, 12, 5).", flush=True)
    if width >= 9:
        print("Eight-column hit (R, U, V, D) = (13, 13, 19, 5).", flush=True)


def sweep(pool, n, cap, layer, details, jobs):
    maxima = (cap,) if layer else range(1, cap+1)
    vectors = ((a,) + tail for a in maxima
               for tail in combinations_with_replacement(range(a, 0, -1), n-1))
    count = comb(cap + n - 2, n - 1) if layer else comb(cap + n - 1, n)
    totals = Counter()
    for index, result in enumerate(bounded_map(pool, run, vectors, jobs), 1):
        totals.update(result["num"])
        if details:
            print(json.dumps(result, separators=(",", ":")), file=details, flush=True)
        if result["hits"]:
            print("Candidate gap of two or more", result, flush=True)
        if index % 250 == 0 or index == count:
            print(index, "/", count, dict(totals), flush=True)
    assert totals["vectors"] == count
    assert totals["settings"] == totals["fixed"] + totals["follow"] + totals["hits"]


def main():
    if not __debug__ or sys.byteorder != "little" or ct.sizeof(ct.c_void_p) != 8:
        raise SystemExit("Use 64-bit little-endian Python with assertions enabled")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("columns", type=int, choices=range(6, 10))
    ap.add_argument("cap", type=int, choices=range(1, 16))
    ap.add_argument("--cc", help="path to C11 compiler")
    ap.add_argument("--native", action="store_true", help="optimize for the current CPU")
    ap.add_argument("--power", type=int, default=20, choices=range(1, 23),
                    help="log2 of cache slots per worker")
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--layer", action="store_true", help="require the maximum capacity to equal cap")
    ap.add_argument("--compare", action="store_true", help="cross-check the controls with Python")
    ap.add_argument("--controls-only", action="store_true")
    ap.add_argument("--terminal", action="store_true",
                    help="use formulas for two or three hidden entries at zero budget")
    ap.add_argument("--details", type=Path, help="create a new JSON lines file of per-vector results")
    args = ap.parse_args()
    if args.jobs < 1:
        ap.error("--jobs must be positive")
    if args.controls_only and args.details:
        ap.error("--details requires a grid")
    width = max(args.cap, 9 if args.compare else 6)
    with TemporaryDirectory(prefix="wf-grid-") as tmp:
        path = compile_grid(Path(tmp), args.cc, width, args.native, terminal=args.terminal)
        with ProcessPoolExecutor(max_workers=args.jobs, initializer=start,
                                 initargs=(path, width, args.power)) as pool:
            check_controls(pool, args.compare, width)
            if args.controls_only:
                return
            if args.details:
                with args.details.open("x", encoding="utf8") as file:
                    sweep(pool, args.columns, args.cap, args.layer, file, args.jobs)
            else:
                sweep(pool, args.columns, args.cap, args.layer, None, args.jobs)


if __name__ == "__main__":
    main()
