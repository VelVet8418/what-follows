"""Direct replay of 144 generated nine-column settings.

The first twelve recur in round-witnesses.csv. This is a finite family
test with no extrapolation beyond its stated bounds.
Python 3.10+, standard library. SPDX-License-Identifier: MIT
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
import csv
from pathlib import Path

from check_rounds import Replay, ways

COLUMNS = "m capacities R U V D rounds passing feasible roots".split()
DATA = Path(__file__).resolve().parent / "data"


def settings():
    for b in range(8, 16):
        head = (b, b, b - 1, b - 2, b - 3, b - 3)
        for j in range(3, b - 3):
            for slack in range(3 if j == 3 else 1, 4):
                yield head + (j, 3, 2), 2 * b - 2 + slack, 2 * b - 2, 3 * b - 3
        for j in range(5, b - 3):
            yield head + (j, 4, 3), 2 * b, 2 * b - 1, 3 * b - 3


def replay(item):
    c, r, u, v = item
    assert 0 < r <= sum(c) // 2
    g = Replay(c, r, u, v)
    try:
        assert g.win(7, 7) and not g.win(7, 6)
        assert not g.roots(7, 2) and g.win(8, 1)
        roots = "".join(chr(65 + i) for i, in g.roots(7))
        assert roots == ("GH" if c[6] == 3 else "G")
        return [9, " ".join(map(str, c)), r, u, v, 7, 7, len(g.rows), g.total, roots]
    finally:
        g.clear()


def read(name):
    with (DATA / name).open(encoding="utf8", newline="") as stream:
        reader = csv.reader(stream)
        assert next(reader) == COLUMNS
        return [tuple(r) for r in reader]


def verify(entries):
    rows = read("round-ladder.csv")
    for item, row in zip(entries, rows, strict=True):
        c, r, u, v = item
        assert tuple(map(int, row[1].split())) == c
        assert tuple(map(int, row[2:7])) == (r, u, v, 7, 7)
        assert row[0] == "9" and 0 < int(row[7]) < int(row[8]) == ways(c, r)
        assert row[9] == ("GH" if c[6] == 3 else "G")
    assert len({row[1] for row in rows}) == 72
    assert sum(row[9] == "G" for row in rows) == 136
    assert sum(int(row[7]) for row in rows) == 976532
    assert sum(int(row[8]) for row in rows) == 799118982
    grid = set(read("round-witnesses.csv"))
    assert set(rows) & grid == set(rows[:12])
    print("144 cases on 72 vectors, 12 in the grid through capacity nine")
    return rows


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--full", action="store_true", help="Replay every labelled row.")
    parser.add_argument("--export", type=Path, help="Recompute all settings into a new CSV.")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("Select a positive worker count.")
    entries = list(settings())
    assert len(entries) == len(set(entries)) == 144
    if not args.export:
        expected = verify(entries)
        if not args.full:
            assert tuple(map(str, replay(entries[0]))) == expected[0]
            print("PASS coverage and one direct replay")
            return
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        output = []
        for index, row in enumerate(pool.map(replay, entries), 1):
            output.append(row)
            if index % 8 == 0:
                print(index, "/", len(entries), row, flush=True)
    if args.export:
        with args.export.open("x", encoding="utf8", newline="") as stream:
            writer = csv.writer(stream, lineterminator="\n")
            writer.writerow(COLUMNS)
            writer.writerows(output)
    else:
        assert [tuple(map(str, row)) for row in output] == expected
    print("passing", sum(row[7] for row in output), "feasible", sum(row[8] for row in output))
    print("PASS")


if __name__ == "__main__":
    main()
