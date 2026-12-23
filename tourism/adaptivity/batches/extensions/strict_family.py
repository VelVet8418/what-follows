"""Exact batch costs for three unbounded classes of eight-column ledgers.

The finite step checks affine inequalities over whole orthants, then
enumerates every feasible row at 13 representatives. See STRICT_FAMILY.md.
Python 3.10+, standard library. SPDX-License-Identifier: MIT
"""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import csv
from functools import cache
from itertools import combinations, product
from pathlib import Path

from check_rounds import Replay
from ladder_counts import total

DATA = Path(__file__).resolve().parent / "data"
LETTERS = "ABCDEFGH"
N = tuple(range(8))
TRIPLES = tuple(combinations(N, 3))
P = (2, 1, 1, 1, 0, 0, 0, 0)
T = (1, 1, 1, 0, 0, 0, 0, 0)
Z = (1, 1, 0, 1, 0, 0, 0, 0)
PROFILES = ((7, 7, 5, 5, 5), (7, 7, 6, 5, 5), (7, 6, 5, 5, 5))
PASSING = (305, 279, 241)
FIELDS = "branch e t capacities R U V passing feasible one two three four five roots".split()


def instance(p, t, e):
    assert min(p, t, e) >= 0
    c = (12 + 2 * p + t + e, 9 + p + t + e, 9 + p + t, 7 + p + e, 4, 2, 2, 1)
    r = 17 + 2 * p + t + e
    return c, r, r - 1, sum(c) - r - 5


# A tuple (a,b,c,d) denotes a + b*p + c*t + d*z. For branches 0,1,
# e is fixed and z is zero. On branch 2, e = 2+z.
def const(x):
    return x, 0, 0, 0


def evaluate(a, p, t, z):
    return a[0] + a[1] * p + a[2] * t + a[3] * z


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b, strict=True))


def nonnegative(a):
    """1 for always, -1 for never, 0 for undecided."""
    if min(a) >= 0:
        return 1
    if a[0] < 0 and max(a[1:]) <= 0:
        return -1
    return 0


def distribute(indices, room):
    """Nonnegative assignments with sum at most room."""
    if room < 0:
        return
    if not indices:
        yield {}
        return
    for x in range(room + 1):
        for rest in distribute(indices[1:], room - x):
            yield {indices[0]: x, **rest}


def capacities(branch):
    z = int(branch == 2)
    c, r, _, _ = instance(0, 0, branch)
    return tuple(zip(c, P, T, (z * x for x in Z), strict=True)), (r, 2, 1, z)


@cache
def forms(branch):
    c, r = capacities(branch)
    good = set()
    events = Counter()
    for I in TRIPLES:
        for J in TRIPLES:
            left, right = set(I), set(J)
            outside = set(N) - left - right
            if sum(c[i][0] for i in outside) > 6:
                continue
            assert all(c[i][1:] == (0, 0, 0) for i in outside)
            overlap = left & right
            assert len(overlap) <= 1
            for low in distribute(sorted(set(N) - left), 1):
                room = 5 - sum(c[i][0] - low[i] for i in outside)
                for high in distribute(sorted(left - right), room):
                    # Values above a constant capacity are impossible. No
                    # variable capacity is below 7, and this allowance is 5.
                    if any(x > c[i][0] for i, x in high.items()):
                        assert any(x > c[i][0] and not any(c[i][1:]) for i, x in high.items())
                        continue
                    x = {i: const(v) for i, v in low.items()}
                    for i, v in high.items():
                        x[i] = sub(c[i], const(v))
                    rem = r
                    for a in x.values():
                        rem = sub(rem, a)
                    if overlap:
                        (k,) = overlap
                        x[k] = rem
                        conditions = rem, sub(c[k], rem)
                    else:
                        conditions = rem, sub(const(0), rem)
                    verdict = [nonnegative(a) for a in conditions]
                    if -1 in verdict:
                        events["never"] += 1
                        continue
                    assert verdict == [1, 1], (branch, I, J, conditions)
                    assert all(nonnegative(x[i]) == nonnegative(sub(c[i], x[i])) == 1 for i in N)
                    assert tuple(sum(v) for v in zip(*x.values(), strict=True)) == r
                    events["always"] += 1
                    good.add(tuple(x[i] for i in N))
    assert sum(events.values()) == 4540
    assert events["always"] == (467, 431, 349)[branch] and len(good) == PASSING[branch]
    return tuple(sorted(good))


def anchors():
    """The least point in each class after sorting the two middle columns."""
    for branch, high in ((0, 1), (1, 2)):
        for t in range(high + 1):
            yield branch, t, 0
    for z in (0, 1):
        for gap in range(4):
            yield 2, gap + z, z


def representative(t, e):
    if e < 2:
        return e, min(t, e + 1), 0
    z, t = sorted((e - 2, t))
    return 2, min(z, 1) + min(t - z, 3), min(z, 1)


def local(a, anchor):
    """New coordinates are p, any extra gap and any extra common shift."""
    branch, t, z = anchor
    if branch < 2:
        return evaluate(a, 0, t, 0), a[1], a[2] * int(t == branch + 1), 0
    return evaluate(a, 0, t, z), a[1], a[2] * int(t - z == 3), (a[2] + a[3]) * z


def check_signature(anchor):
    """Equality, successor, positivity and room on all passing rows."""
    branch, t, z = anchor
    assert representative(t, branch + z) == anchor
    caps, _ = capacities(branch)
    for i in N:
        # It suffices to compare consecutive distinct values, with both
        # endpoints included. Larger gaps cannot shrink.
        column = {local(x[i], anchor) for x in forms(branch)}
        column.update((const(0), local(caps[i], anchor)))
        values = sorted(column)
        for a, b in zip(values, values[1:]):
            diff = sub(b, a)
            assert min(diff[1:]) >= 0 and diff[0] > 0, (anchor, i, a, b)
            assert diff[0] >= 2 or not any(diff[1:]), (anchor, i, a, b)


def passing_rows(p, t, e):
    """Evaluate the complete positive table in original column order."""
    return sorted(
        tuple(evaluate(a, p, t, max(0, e - 2)) for a in row) for row in forms(min(e, 2))
    )


def replay(params):
    p, t, e = params
    branch = min(2, e)
    c, r, u, v = instance(p, t, e)
    g = Replay(c, r, u, v)
    assert g.rows == passing_rows(p, t, e)
    assert len(g.rows) == PASSING[branch] and g.total == total(c, r)
    # D=5 makes all smaller costs impossible even with unlimited batches.
    assert not g.win(4, 4)
    profile = tuple(next(d for d in range(5, 8) if g.win(d, n)) for n in range(1, 6))
    roots = "".join(LETTERS[i] for (i,) in g.roots(5))
    assert profile == PROFILES[branch] and roots == ("D", "D", "ACDE")[branch]
    g.clear()
    return (branch, e, t, " ".join(map(str, c)), r, u, v, len(g.rows), g.total, *profile, roots)


def compare(name, fields, rows, export):
    path = DATA / name
    if export:
        with path.open("x", encoding="utf8", newline="") as stream:
            writer = csv.writer(stream, lineterminator="\n")
            writer.writerow(fields)
            writer.writerows(rows)
    with path.open(encoding="utf8", newline="") as stream:
        header, *actual = csv.reader(stream)
        assert header == fields
        assert actual == [list(map(str, row)) for row in rows]
    print("PASS", name, len(rows), flush=True)


def run(args):
    assert __debug__
    if args.case:
        p, t, e = args.case
        anchor = representative(t, e)
        check_signature(anchor)
        c, r, u, v = instance(p, t, e)
        print("capacities", c, "R,U,V", r, u, v, "class", anchor)
        print("passing", len(passing_rows(p, t, e)), "feasible", total(c, r))
        print("optima 1,2,3,4,5+", PROFILES[min(2, e)])
        return
    classes = list(anchors())
    for a in classes:
        check_signature(a)
    print("PASS affine tests and local comparisons", len(classes), "classes", flush=True)
    encoded = [(b, *(" ".join(map(str, a)) for a in row)) for b in range(3) for row in forms(b)]
    compare("strict-forms.csv", ["branch", *LETTERS], encoded, args.export)
    points = [(0, t, b + z) for b, t, z in classes]
    assert len(set(points)) == 13
    extra = []
    if args.full:
        extra = sorted(set(product(range(3), range(6), range(6))) - set(points))
    if args.jobs == 1:
        answers = list(map(replay, points + extra))
    else:
        with ProcessPoolExecutor(args.jobs) as pool:
            answers = list(pool.map(replay, points + extra))
    compare("strict-classes.csv", FIELDS, answers[: len(points)], args.export)
    if args.full:
        out = sorted(
            (p, *result) for (p, _, _), result in zip(points + extra, answers, strict=True)
        )
        assert (len(out), sum(x[8] for x in out), sum(x[9] for x in out)) == (
            108,
            27864,
            13876461,
        )
        compare("strict-replays.csv", ["p", *FIELDS], out, args.export)
        # Sorting capacities identifies some inputs that differ only by exchanging C and D.
        distinct = {(tuple(sorted(map(int, x[4].split()))), *x[5:8]): x[8:10] for x in out}
        print(
            "Up to column order",
            len(distinct),
            "passing",
            sum(x[0] for x in distinct.values()),
            "feasible",
            sum(x[1] for x in distinct.values()),
        )
    print(
        "PASS direct replays",
        len(answers),
        "passing",
        sum(x[7] for x in answers),
        "feasible",
        sum(x[8] for x in answers),
        flush=True,
    )


def main():
    if not __debug__:
        raise SystemExit("Use Python without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--full", action="store_true", help="also enumerate the small parameter cube"
    )
    parser.add_argument("--case", nargs=3, type=int, metavar=("P", "T", "E"))
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--export", action="store_true", help="write fresh files only")
    args = parser.parse_args()
    if args.jobs < 1 or (args.case and min(args.case) < 0):
        parser.error("Use nonnegative parameters and a positive worker count.")
    if args.case and (args.full or args.export):
        parser.error("--case is a separate calculation.")
    run(args)


if __name__ == "__main__":
    main()
