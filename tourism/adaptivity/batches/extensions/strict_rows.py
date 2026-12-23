"""Enumerate certificates and round budgets for the strict eight-column example.

Direct reply partitions, Python 3.10+, standard library, assertions enabled.
SPDX-License-Identifier: MIT
"""

import argparse
from collections import Counter
import csv
from itertools import combinations
from operator import itemgetter
from pathlib import Path

from strict_material import C, R, U, V, IDX
from check_rounds import Replay, tables, accepts

DATA = Path(__file__).resolve().parent / "data"
FIELDS = ("x", "pass", "minimum", "one_certificate", "number_minimum")
ALPHABET = "ABCDEFGH"


def route(d, i, j):
    """Return the last two columns using only the first three answers."""
    if d < 5:
        return (5, 6) if 12 <= i + j <= 14 else (1, 2)
    return (5, 6) if d + max(i, j) == 14 else (0, 4)


def menus():
    """A positive transcript table and its base-13 encoding for the Lean plan."""
    counts = Counter()
    refused = set()
    for x in tables(C, R):
        d = x[3]
        second = (0, 4) if d < 5 else (1, 2)
        i, j = (x[k] for k in second)
        third = route(d, i, j)
        transcript = (d, letters(second), i, j, letters(third), x[third[0]], x[third[1]])
        if accepts(C, x, U, V):
            counts[transcript] += 1
        else:
            refused.add(transcript)
    assert counts.keys().isdisjoint(refused) and sum(counts.values()) == 305
    assert len(counts) == 147 and len(refused) == 12467
    accepted = Counter()
    out = []
    for key, mult in sorted(counts.items()):
        d, _, i, j, _, a, b = key
        accepted[d, i, j] |= 1 << (13 * a + b)
        out.append(tuple(map(str, (*key, mult))))
    print(
        "passing and failing transcripts",
        len(out),
        len(refused),
        "nonempty prefixes",
        len(accepted),
    )
    masks = []
    for d in range(8):
        height, width = (13, 5) if d < 5 else (10, 10)
        masks.append([[accepted[d, i, j] for j in range(width)] for i in range(height)])
    assert len(accepted) == 63
    source = (DATA.parent / "formal" / "StrictEightRounds.lean").read_text(encoding="utf8")
    assert "[" + ",\n   ".join(str(x) for x in masks) + "]" in source
    return out, masks


def letters(q):
    return "".join(ALPHABET[i] for i in q)


def records():
    """The same replies force a label iff their group contains only one label."""
    xs = list(tables(C, R))
    good = [accepts(C, x, U, V) for x in xs]
    assert len(xs) == 38452 and sum(good) == 305
    first = [""] * len(xs)
    count = [0] * len(xs)
    for size in range(1, 5):
        pending = [i for i, n in enumerate(count) if not n]
        for q in combinations(IDX, size):
            project = itemgetter(*q)
            no = set()
            yes = set()
            for x, ok in zip(xs, good):
                (yes if ok else no).add(project(x))
            mixed = no & yes
            name = letters(q)
            for i in pending:
                if project(xs[i]) not in mixed:
                    if not count[i]:
                        first[i] = name
                    count[i] += 1
    assert min(count) > 0
    hist = Counter((int(ok), len(q)) for ok, q in zip(good, first))
    assert hist == {
        (0, 1): 20856,
        (0, 2): 17126,
        (0, 3): 165,
        (1, 2): 18,
        (1, 3): 233,
        (1, 4): 54,
    }
    print("certificate sizes by label", sorted(hist.items()), flush=True)
    result = [
        (" ".join(map(str, x)), str(int(ok)), str(len(q)), q, str(n))
        for x, ok, q, n in zip(xs, good, first, count, strict=True)
    ]
    return result


def profile():
    g = Replay(C, R, U, V)
    try:
        values = [next(b for b in range(5, 8) if g.win(b, a)) for a in range(1, 6)]
        assert values == [7, 7, 5, 5, 5]
        assert not g.win(4, 4) and g.roots(5) == ((3,),) and not g.roots(5, 2)
        print("one through five rounds", values, "unique first choice D")
        free = tuple(i for i in IDX if i != 3)
        policies = []
        for a in range(C[3] + 1):
            group = g.by[3].get(a, 0)
            second = (0, 4) if a < 5 else (1, 2)
            rest = tuple(i for i in free if i not in second)
            active = g.split(group, free, R - a, second)
            assert g.works(group, free, R - a, 4, 2, second)
            for (b, c), mask, r in sorted(active):
                last = [q for q in combinations(rest, 2) if g.works(mask, rest, r, 2, 1, q)]
                assert last and route(a, b, c) in last
                policies.append(
                    tuple(
                        map(
                            str,
                            (
                                a,
                                letters(second),
                                b,
                                c,
                                " ".join(letters(q) for q in last),
                                mask.bit_count(),
                                g.count(rest, r),
                            ),
                        )
                    )
                )
            print(
                "D",
                a,
                "passing",
                group.bit_count(),
                "all",
                g.count(free, R - a),
                "next",
                letters(second),
                "mixed replies",
                len(active),
            )
        assert len(policies) == 57 and sum(int(r[5]) for r in policies) == 287
        assert sum(int(r[6]) for r in policies) == 3185
        return policies
    finally:
        g.clear()


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path, help="Write new files to an existing directory.")
    args = parser.parse_args()
    items = [
        ("strict-certificates.csv", FIELDS, records()),
        (
            "strict-rounds.csv",
            ("D_reply", "second", "reply_1", "reply_2", "last_pairs", "passing", "feasible"),
            profile(),
        ),
        (
            "strict-pass.csv",
            ("D_reply", "second", "reply_1", "reply_2", "third", "reply_3", "reply_4", "rows"),
            menus()[0],
        ),
    ]
    for name, header, rows in items:
        if args.export:
            with (args.export / name).open("x", encoding="utf8", newline="") as f:
                writer = csv.writer(f, lineterminator="\n")
                writer.writerow(header)
                writer.writerows(rows)
        else:
            with (DATA / name).open(encoding="utf8", newline="") as f:
                reader = csv.reader(f)
                assert next(reader) == list(header)
                assert [tuple(r) for r in reader] == rows
        print("PASS", name, len(rows))


if __name__ == "__main__":
    main()
