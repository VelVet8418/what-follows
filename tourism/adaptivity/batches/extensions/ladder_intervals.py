"""Seven questions in seven rounds on an unbounded family of nine columns.

See LADDER.md for the interval reduction. Python 3.10+, standard library.
The solver uses sets of residual totals. No row table or model is read.
SPDX-License-Identifier: MIT
"""

import argparse
from collections import Counter
import csv
from functools import cache
from itertools import combinations
from pathlib import Path

DATA = Path(__file__).resolve().parent / "data"
FIELDS = "b j H I R U V j_unbounded gap_unbounded D rounds roots".split()
# (first slack, tail shift, G=H). The last two capacities are 3+s and 2+s.
FAMILIES = ((1, 0, False), (2, 0, False), (3, 0, False), (3, 0, True), (1, 1, False))
EXPECTED = (460, 700, 990, 31, 437)
MEET, JOIN, HEAD, VARIABLE, CONSTANT = range(5)


def columns(b, j, s):
    return b, b, b - 1, b - 2, b - 3, b - 3, j, 3 + s, 2 + s


def cutoff(w, b, slack):
    """All answers from this one through w have the same effects on both tests."""
    return min(w, max(slack + 1, 4 - (b - w)))


def bounds(slack, s, tied):
    j0 = 3 if tied else 4 + s
    b0 = max(8, j0 + 4)
    limit = sum(cutoff(w, b0, slack) for w in columns(b0, j0, s))
    assert 23 <= limit <= 33
    return (3 if tied else limit), limit + 3


def representatives(slack, s, tied):
    high, distance = bounds(slack, s, tied)
    for j in range(3 if tied else 4 + s, high + 1):
        for gap in range(max(4, 8 - j), distance + 1):
            b = j + gap
            u = 2 * b - 2 + s
            yield (
                b,
                j,
                3 + s,
                2 + s,
                u + slack,
                u,
                3 * b - 3,
                int(not tied and j == high),
                int(gap == distance),
            )


def normalize(b, j, slack, s):
    tied = j == 3
    assert (slack, s, tied) in FAMILIES and b >= 8 and b - j >= 4 and (tied or j >= 4 + s)
    high, distance = bounds(slack, s, tied)
    small = min(j, high)
    return small + min(b - j, distance), small


def evaluate(gate, values, b, j):
    """The bit in position r represents membership of residual total r."""
    op, i, a, last = gate
    z = values[i]
    if op == MEET:
        return z & values[a]
    if op == JOIN:
        return z | values[a]
    end = b - last if op == HEAD else j if op == VARIABLE else last
    # Add the integer interval [a,end]. After each doubling all shifts
    # from zero through step-1 have been included.
    width = end - a
    assert width >= 0
    step = 1
    while step <= width:
        z |= z << step
        width -= step
        step *= 2
    return (z | (z << width)) << a


def circuit(slack, s, tied):
    """Compile the common set recurrence at the largest representative.

    Gate zero is the empty set, gate one the singleton {0}. Every operation
    is monotone in the widths of the answer intervals. A gate empty even
    at the largest widths can therefore be discarded for all smaller ones.
    """
    j, gap = bounds(slack, s, tied)
    b = j + gap
    c = columns(b, j, s)
    gates = [None, None]
    maximum = [0, 1]
    index = {}

    def save(code):
        if code in index:
            return index[code]
        value = evaluate(code, maximum, b, j)
        if not value:
            return 0
        i = len(gates)
        index[code] = i
        gates.append(code)
        maximum.append(value)
        return i

    def meet(i, k):
        if i is None or i == k:
            return k
        if not (i and k):
            return 0
        return save((MEET, min(i, k), max(i, k), 0))

    def join(i, k):
        if not i or i == k:
            return k
        if not k:
            return i
        return save((JOIN, min(i, k), max(i, k), 0))

    def add(i, v, w):
        if not i or w == 0:
            return i
        if w > v:
            if w >= b - 3:
                return save((HEAD, i, v, b - w))
            if not tied and w == j:
                return save((VARIABLE, i, v, 0))
        return save((CONSTANT, i, v, w))

    @cache
    def update(state, w, v):
        if not state:
            return ()
        top, outside, deficits = state
        x = min(v, slack + 1)
        d = min(b - w + v, 4)
        outside += min(top[0], x)
        if outside > slack:
            return ()
        if x > top[0]:
            top = tuple(sorted(top[1:] + (x,)))
        if d < deficits[2]:
            deficits = tuple(sorted(deficits[:2] + (d,)))
        return top, outside, deficits

    @cache
    def replies(w):
        k = cutoff(w, b, slack)
        return tuple((v, v) for v in range(k)) + ((k, w),)

    @cache
    def labels(free, state):
        """Residual totals for which a pass, respectively failure, exists."""
        if not state:
            fail = 1
            for w in free:
                fail = add(fail, 0, w)
            return 0, fail
        if not free:
            return (1, 0) if sum(state[2]) <= 3 else (0, 1)
        w = free[-1]
        yes = no = 0
        for v, end in replies(w):
            good, bad = labels(free[:-1], update(state, w, v))
            yes = join(yes, add(good, v, end))
            no = join(no, add(bad, v, end))
        return yes, no

    @cache
    def singles(free):
        return [
            (w, free[:i] + free[i + 1 :]) for i, w in enumerate(free) if not i or free[i - 1] != w
        ]

    @cache
    def pairs(free):
        return sorted(
            {
                (w, x, free[:i] + free[i + 1 : k] + free[k + 1 :])
                for (i, w), (k, x) in combinations(enumerate(free), 2)
            }
        )

    @cache
    def query(rest, state, w, save_round):
        failed = 0
        for v, end in replies(w):
            child = update(state, w, v)
            if child:
                failed = join(failed, add(loss(rest, child, save_round), v, end))
        return failed

    @cache
    def loss(free, state, save_round):
        """Budget len(free)-2. With save_round, one fewer round is available."""
        if not state:
            return 0
        if len(free) == 2 + save_round:
            return meet(*labels(free, state))
        bad = None
        for w, rest in singles(free):
            bad = meet(bad, query(rest, state, w, save_round))
            if not bad:
                return 0
        if save_round:
            for w, x, rest in pairs(free):
                # Choose both indices before taking either union over replies.
                failed = 0
                for v, end in replies(w):
                    child = update(state, w, v)
                    if child:
                        failed = join(failed, add(query(rest, child, x, False), v, end))
                bad = meet(bad, failed)
                if not bad:
                    return 0
        return bad

    state = (0, 0, 0), 0, (4, 4, 4)
    strict = loss(c, state, True)
    roots = [query(c[:i] + c[i + 1 :], state, w, False) for i, w in enumerate(c)]
    for fn in (replies, update, labels, singles, pairs, query, loss):
        fn.cache_clear()
    index.clear()
    maximum.clear()
    # Discard computations no longer needed after intersecting with zero.
    used = {0, 1}

    def visit(i):
        if i in used:
            return
        used.add(i)
        op, k, a, _ = gates[i]
        visit(k)
        if op in (MEET, JOIN):
            visit(a)

    for i in [strict, *roots]:
        visit(i)
    order = sorted(used)
    renumber = {i: r for r, i in enumerate(order)}
    active = []
    for i in order[2:]:
        op, k, a, w = gates[i]
        active.append((op, renumber[k], renumber[a] if op in (MEET, JOIN) else a, w))
    check_bounds(active, slack, s, tied)
    return active, [renumber[i] for i in [strict, *roots]]


def check_bounds(gates, slack, s, tied):
    """Bound every path in the expression, using the conditions of LadderLimit."""
    limit = bounds(slack, s, tied)[1] - 3
    min_j = 3 if tied else 4 + s
    min_b = max(8, min_j + 4)
    # Maxima of lower-end cost, j multiplicity and constant in an upper end.
    cost = [(0, 0, 0), (0, 0, 0)]
    for op, i, v, w in gates:
        low, variable, fixed = cost[i]
        if op in (MEET, JOIN):
            low, variable, fixed = map(max, cost[i], cost[v])
        else:
            low += v
            if op == HEAD:
                assert 0 <= w <= 3 and v <= min_b - w
            elif op == VARIABLE:
                assert not tied and v <= min_j
                variable += 1
            else:
                assert op == CONSTANT and v <= w
                fixed += w
        assert low <= limit and variable <= 1 and fixed <= limit
        cost.append((low, variable, fixed))


def solve(plan, b, j, total):
    gates, outputs = plan
    values = [0, 1]
    for gate in gates:
        values.append(evaluate(gate, values, b, j))
    failed = [bool(values[k] & (1 << total)) for k in outputs]
    return failed[0], "".join(
        letter for letter, bad in zip("ABCDEFGHI", failed[1:], strict=True) if not bad
    )


def table(rebuild=False):
    rows = []
    for family, n in zip(FAMILIES, EXPECTED, strict=True):
        settings = list(representatives(*family))
        assert len(settings) == n
        if rebuild:
            plan = circuit(*family)
        for setting in settings:
            b, j, h, i, r, u, v, open_j, open_gap = setting
            assert normalize(b, j, r - u, h - 3) == (b, j)
            assert 2 * r <= sum(columns(b, j, h - 3)) and v == 3 * b - 3
            expected = "GH" if j == 3 else "G"
            if rebuild:
                fewer_fails, roots = solve(plan, b, j, r)
                assert fewer_fails and roots == expected, (setting, fewer_fails, roots)
            rows.append((*setting, 7, 7, expected))
        if rebuild:
            print("checked", family, n, "representatives", len(plan[0]), "operations", flush=True)
            del plan
    assert len(set(rows)) == len(rows) == 2618
    return rows


def compare_ladder(rows):
    d = {(b, j, h, i, r, u, v): roots for b, j, h, i, r, u, v, _, _, _, _, roots in rows}
    assert len(d) == len(rows)
    with (DATA / "round-ladder.csv").open(encoding="utf8", newline="") as file:
        sample = list(csv.DictReader(file))
    assert len(sample) == 144
    direct = set()
    for rec in sample:
        c = tuple(map(int, rec["capacities"].split()))
        assert c == columns(c[0], c[6], c[7] - 3)
        key = c[0], *c[6:], *(int(rec[k]) for k in ("R", "U", "V"))
        assert d[key] == rec["roots"] and rec["D"] == rec["rounds"] == "7"
        direct.add(key)
    assert len(direct) == 144 and Counter(d.values()) == {"G": 2587, "GH": 31}
    with (DATA / "round-witnesses.csv").open(encoding="utf8", newline="") as file:
        grid = list(csv.DictReader(file))
    shared = set()
    for rec in grid:
        c = tuple(map(int, rec["capacities"].split()))
        if len(c) != 9 or c != columns(c[0], c[6], c[7] - 3):
            continue
        key = c[0], *c[6:], *(int(rec[k]) for k in ("R", "U", "V"))
        if key in d:
            assert d[key] == rec["roots"] and rec["D"] == rec["rounds"] == "7"
            shared.add(key)
    assert len(grid) == 993 and len(shared) == 12 and shared <= direct
    assert len(grid) + len(d) - len(shared) == 3599


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="Evaluate all five recurrences.")
    parser.add_argument("--export", type=Path, help="Compute and write a new CSV file.")
    parser.add_argument(
        "--case",
        type=int,
        nargs=4,
        metavar=("B", "J", "H", "SLACK"),
        help="Normalize one setting and evaluate it without a CSV.",
    )
    args = parser.parse_args()
    if args.case:
        b, j, h, slack = args.case
        s = h - 3
        if args.full or args.export:
            parser.error("Use --case separately.")
        if (slack, s, j == 3) not in FAMILIES or b < 8 or j > b - 4 or (j != 3 and j < 4 + s):
            parser.error("Choose one of the five parameter ranges in LADDER.md.")
        small, tail = normalize(b, j, slack, s)
        plan = circuit(slack, s, j == 3)
        fails, roots = solve(plan, small, tail, 2 * small - 2 + s + slack)
        assert fails and roots == ("GH" if j == 3 else "G")
        print("Normalized b and j", small, tail, "optimal first columns", roots)
        print("PASS seven questions in seven rounds, six rounds insufficient")
        return
    rows = table(args.full or args.export is not None)
    compare_ladder(rows)
    if args.export:
        with args.export.open("x", encoding="utf8", newline="") as file:
            writer = csv.writer(file, lineterminator="\n")
            writer.writerow(FIELDS)
            writer.writerows(rows)
    else:
        with (DATA / "ladder-classes.csv").open(encoding="utf8", newline="") as file:
            reader = csv.reader(file)
            assert next(reader) == FIELDS
            assert list(reader) == [list(map(str, row)) for row in rows]
    print("classes by unbounded coordinates", dict(Counter((r[7], r[8]) for r in rows)))
    print(
        "PASS",
        len(rows),
        "representatives, matching 144 stored direct replays",
        "(coverage and recurrence)" if args.full or args.export else "(coverage only)",
    )


if __name__ == "__main__":
    main()
