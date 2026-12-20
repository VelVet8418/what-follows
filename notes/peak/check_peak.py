"""Reproduce small checks for peak.tex with Python 3.10+ and no dependencies.

Run python check_peak.py for synthetic checks. Add --snapshot followed by
the path to the project's eu27.csv to verify the Saarland illustration.
All comparisons are exact. The two-row oracle eliminates inequalities
in the entries of a table independently of the aggregate cut test.
"""

import csv
from argparse import ArgumentParser
from collections import deque
from fractions import Fraction as F
from itertools import accumulate, combinations, product
from math import floor
from pathlib import Path
from random import Random


def require(condition, context):
    if not condition:
        raise AssertionError(context)


def curve(values, widths):
    """Evaluate at every integer duration, using integer period lengths."""
    rates = sorted((F(v, w) for v, w in zip(values, widths)
                    for _ in range(w)), reverse=True)
    return (F(0), *accumulate(rates))


def feasible(inequalities):
    """Exact Fourier-Motzkin elimination for a small bounded instance.

    Each pair (a,b) represents a dot x <= b. Collapse positive multiples
    of identical left-hand sides before each elimination step.
    """
    while True:
        tight = {}
        for a, b in inequalities:
            scale = next((abs(t) for t in a if t), None)
            if scale is None:
                if b < 0:
                    return False
                continue
            key = tuple(t / scale for t in a)
            val = b / scale
            if key not in tight or val < tight[key]:
                tight[key] = val
        if not tight:
            return True
        plus, minus, keep = [], [], []
        for a, b in tight.items():
            if a[-1] > 0:
                plus.append((a[:-1], b, a[-1]))
            elif a[-1] < 0:
                minus.append((a[:-1], b, -a[-1]))
            else:
                keep.append((a[:-1], b))
        for p, pb, pu in plus:
            for n, nb, nu in minus:
                keep.append((tuple(x*nu+y*pu for x, y in zip(p, n)),
                             pb*nu+nb*pu))
        inequalities = keep


def direct_test(c, widths, row_total, bounds):
    """Check a two-row table directly, with per-duration upper bounds.

    An extreme point of the period selection box sliced by one equality
    has at most one partly used period. For integer durations and lengths
    we may enumerate all such selections using integer used lengths.
    """
    m = len(c)
    inequalities = []

    def add(a, b):
        # Row 1 ends in row_total - sum of previous coordinates.
        inequalities.append((tuple(F(x - a[-1]) for x in a[:-1]),
                             F(b - a[-1]*row_total)))

    for j, cap in enumerate(c):
        e = tuple(F(k == j) for k in range(m))
        add(e, cap)
        add(tuple(-v for v in e), 0)

    for used in product(*(range(w+1) for w in widths)):
        t = sum(used)
        if t not in bounds[0] and t not in bounds[1]:
            continue
        if sum(0 < u < w for u, w in zip(used, widths)) > 1:
            continue
        coeff = tuple(F(u, w) for u, w in zip(used, widths))
        if t in bounds[0]:
            add(coeff, bounds[0][t])
        if t in bounds[1]:
            total = sum(v*z for v, z in zip(coeff, c))
            add(tuple(-v for v in coeff), bounds[1][t]-total)
    return feasible(inequalities)


def points(c, w, h):
    order = sorted(range(len(c)), key=lambda j: F(c[j], w[j]), reverse=True)
    lengths = accumulate(w[j] for j in order)
    return [h, *(t for t in lengths if t > h)]


def signed_delta(r, c, w, h, q):
    C = curve(c, w)
    pairs = sorted(zip(q, r))
    R = tuple(accumulate(x for _, x in pairs))
    W = tuple(accumulate(p*x for p, x in pairs))
    return max(F(h, t)-weight/size-F(h, t)*(sum(r)-C[t])/size
               for t in points(c, w, h) for size, weight in zip(R, W))


def min_count(r, c, Q, h):
    """Cover test for unit lengths, allowing arbitrary nonnegative caps."""
    C = curve(c, (1,)*len(c))
    for size in range(len(r)+1):
        for U in combinations(range(len(r)), size):
            if all(h*C[k] <= sum(h*x if i in U else min(h*x, k*y)
                                 for i, (x, y) in enumerate(zip(r, Q)))
                   for k in range(h, len(c)+1)):
                return size
    raise AssertionError("Inconsistent totals")


def verify_curves():
    rng = Random(1901)
    count = passed = 0
    for m in (2, 3, 4):
        for _ in range(40):
            w = tuple(rng.randint(1, 3) for _ in range(m))
            L = sum(w)
            a = rng.randint(1, L-1)
            c = tuple(rng.randint(1, 15) for _ in range(m))
            r1 = rng.randint(1, sum(c)-1)
            r = (r1, sum(c)-r1)
            b = []
            for x in r:
                slopes = sorted((rng.randint(0, 8) for _ in range(L)),
                                reverse=True)
                slopes[0] += 1
                b.append({t: F(x*sum(slopes[:t]), sum(slopes))
                          for t in range(a, L+1)})
            # All knots of the unknown row curves are at integer times.
            # Inequalities at these times imply them between knots.
            C = curve(c, w)
            predicted = all(C[t] <= b[0][t]+b[1][t]
                            for t in points(c, w, a))
            actual = direct_test(c, w, r1, b)
            require(predicted == actual, ("profile", c, w, r, a, b))
            count += 1
            passed += actual
            q = tuple(row[a]/x for row, x in zip(b, r))
            d = signed_delta(r, c, w, a, q)
            for offset, expected in ((0, True), (-F(1, 10000), False)):
                caps = [{a: x*(u+d+offset)} for x, u in zip(r, q)]
                require(direct_test(c, w, r1, caps) == expected,
                        ("signed bound", c, w, r, a, q, d, offset))
    require(0 < passed < count, "Need both feasible and infeasible profiles")
    print(f"PASS  {count} weighted profile tests ({passed} feasible)")
    print(f"PASS  {2*count} exact LP tests at and below the signed bound")


def verify_examples():
    d = (6, 4, 2, -1, -3, -5, -6, -4, -2, 1, 3, 5)

    def profile(k):
        return tuple(31+k*j for j in d)

    def columns(table):
        return tuple(map(sum, zip(*table)))

    old = (profile(2),)*2
    first = (profile(5), profile(-3))
    second = (profile(1),)*2
    require(columns(first) == columns(second), "12-month margins")
    unit = (1,)*12
    for i in (0, 1):
        for table in (old, first, second):
            x = table[i]
            require(sum(x) == 372 and min(x) > 0 and len(set(x)) == 12, x)
        for t in range(1, 12):
            require(curve(first[i], unit)[t] > curve(old[i], unit)[t]
                    > curve(second[i], unit)[t], ("local", i, t))
            require(curve(columns(old), unit)[t] >
                    curve(columns(first), unit)[t], ("aggregate", t))
    old = ((30, 25, 25, 20), (18, 18, 17, 17), (18, 18, 17, 17), (90, 4, 3, 3))
    X = ((3, 72, 18, 7), (29, 35, 3, 3), (18, 18, 18, 16), (90, 4, 3, 3))
    Y = ((20, 30, 30, 20), (3, 58, 6, 3), (27, 37, 3, 3), (90, 4, 3, 3))
    r, c, Q = tuple(map(sum, old)), columns(X), tuple(map(max, old))
    require(r == tuple(map(sum, X)) == tuple(map(sum, Y)), "4-period rows")
    require(c == columns(Y) == (140, 129, 42, 29), "4-period columns")
    require(min_count(r, c, Q, 1) == 2, "minimum count")
    for table, expected in ((X, {0, 1}), (Y, {1, 2}),
                            ((X[0], X[2], X[1], X[3]), {0, 2})):
        require({i for i, row in enumerate(table) if max(row) > Q[i]} == expected,
                "row identities")
    require(min_count(tuple(3*x for x in r), c*3, Q, 1) == 2, "replicated")
    q = tuple(map(F, Q, r))
    require(signed_delta(r, c, (1,)*4, 1, q) == F(37, 480), "signed bound")
    integer_bound = min(d for x, p in zip(r, q) for j in range(x+1)
                        if (d := F(j, x)-p) >= 0
                        and min_count(r, c, tuple(floor(y*(v+d))
                                                  for y, v in zip(r, q)), 1) == 0)
    require(integer_bound == F(3, 35), "integer optimum")
    b = ({1: 1, 2: 3, 3: 3}, {1: 3, 2: 3, 3: 3})
    C = curve((3, 3, 0), (1,)*3)
    require(all(C[t] <= b[0][t]+b[1][t] for t in range(1, 4))
            and not direct_test((3, 3, 0), (1,)*3, 3, b), "slope assumption")
    require(not direct_test((20, 11, 4, 1), (1,)*4, 20,
                            ({1: 10}, {2: 12})), "different durations")
    c = (5, 3, 3, 3)
    require(direct_test(c, (1,)*4, 7, ({2: 4}, {2: 4})), "continuous solution")
    for row in product(*(range(x+1) for x in c)):
        if sum(row) == 7:
            other = [x-y for x, y in zip(c, row)]
            require(max(sum(sorted(v)[-2:]) for v in (row, other)) > 4,
                    "integer counterexample")
    print("PASS  histories, count, signed bound, slope, unequal durations and integrality")


def check_saarland(path):
    """Read exactly the six source rows used in the worked example."""
    years = ("2024", "2025")
    groups = ("TOTAL", "DOM", "FOR")
    data = {}
    with path.open(encoding="utf-8", newline="") as src:
        for item in csv.DictReader(src):
            if item["geo"] != "DEC0" or item["year"] not in years:
                continue
            key = (item["year"], item["residence"])
            row = tuple(int(item[f"M{j:02d}"]) for j in range(1, 13))
            require(not item["flags"] and key not in data and min(row) >= 0
                    and sum(row) == int(item["TOTAL"]), key)
            data[key] = row

    def peak(row):
        return sum(sorted(row)[-2:])

    old, now = (tuple(data[y, g] for g in groups) for y in years)
    for total, dom, foreign in (old, now):
        require(tuple(map(sum, zip(dom, foreign))) == total, "additivity")
    require(tuple((sum(x), peak(x)) for x in old+now) ==
            ((2390291, 547225), (1898157, 418966), (492134, 128259),
             (2536260, 579545), (2007241, 450757), (529019, 149521)), "source")
    change = tuple(100*(F(peak(x), sum(x))-F(peak(b), sum(b)))
                   for x, b in zip(now, old))
    require(round(change[0], 3) == F(-43, 1000) and min(change[1:]) > 0, "shares")
    u, v = (sum(x)*peak(b)//sum(b) for x, b in zip(now[1:], old[1:]))
    require((u, v) == (443043, 137871), "integer caps")
    c, d, f = now
    swap = (0,)*5 + (12000, -12000) + (0,)*5
    new_d = tuple(x-s for x, s in zip(d, swap))
    new_f = tuple(x+s for x, s in zip(f, swap))
    require(min(new_d+new_f) >= 0 and sum(new_d) == sum(d) and sum(new_f) == sum(f)
            and tuple(map(sum, zip(new_d, new_f))) == c
            and peak(new_d) == 442024 < u and peak(new_f) == 137521 < v, "swap")
    require((u+2*v-c[5]-c[7])//2 == 76189 < f[6] == 76707, "July")
    require(d[5]+d[7] == peak(d) > u and f[6]+f[7] == peak(f) > v, "pairs")
    print("PASS  Saarland source rows, changes, caps, swap and observations")


def positive_tail(total, slots):
    require(total >= slots, "tail too small")
    return (total-slots+1,)+(1,)*(slots-1)


def build_integer_table(r, c, caps):
    """Construct a table with per-row cell caps by augmenting shortest paths."""
    n, m = len(r), len(c)
    source, sink = n+m, n+m+1
    residual = [[0]*(n+m+2) for _ in range(n+m+2)]
    for i, (amount, cap) in enumerate(zip(r, caps)):
        residual[source][i] = amount
        for j in range(m):
            residual[i][n+j] = cap
    for j, amount in enumerate(c):
        residual[n+j][sink] = amount
    while sum(residual[source]):
        pred = {source: None}
        queue = deque([source])
        while queue and sink not in pred:
            u = queue.popleft()
            for v, capacity in enumerate(residual[u]):
                if capacity > 0 and v not in pred:
                    pred[v] = u
                    queue.append(v)
        require(sink in pred, ("infeasible flow", r, c, caps))
        path = []
        v = sink
        while v != source:
            path.append((pred[v], v))
            v = pred[v]
        amount = min(residual[u][v] for u, v in path)
        for u, v in path:
            residual[u][v] -= amount
            residual[v][u] += amount
    result = [tuple(residual[n+j][i] for j in range(m)) for i in range(n)]
    require(all(0 <= min(row) <= max(row) <= cap for row, cap in zip(result, caps)),
            "flow capacities")
    return result


def verify_reduction():
    rng = Random(913)
    count = yes = 0
    for h in (1, 2, 3):
        for m in (h+3, 12):
            for _ in range(32):
                n = rng.randint(2, 6)
                p = rng.randint(1, n-1)
                z = tuple(rng.randint(0, 20) for _ in range(n))
                Z = sum(z)
                T = rng.choice((rng.randint(0, Z), sum(rng.sample(z, p))))
                chosen = next((U for U in combinations(range(n), p)
                               if sum(z[i] for i in U) == T), None)
                target = chosen is not None
                B, g, s = Z+m+1, h+1, m-h-2
                a = tuple(2*B+2*x for x in z)
                A, D = sum(a), 3*p*B+T
                M = D+m+1
                baseline = [(a0,)*(g+1)+positive_tail(B-x, s)
                            for x, a0 in zip(z, a)]
                baseline.append((g*M-m+1,)+(1,)*(m-1))
                c = ((A+M+D,)+(A+M,)*(g-1)+(A-2*p*B-2*T,)
                     + positive_tail((n-p)*B-Z+T, s))
                r = tuple(map(sum, baseline))
                Q = tuple(sum(sorted(row)[-h:]) for row in baseline)
                c0 = tuple(map(sum, zip(*baseline)))
                require(len(c) == m and all(len(row) == m for row in baseline)
                        and min(c) > 0 and min(map(min, baseline)) > 0
                        and c == tuple(sorted(c, reverse=True))
                        and sum(c) == sum(r) and sum(sorted(c0)[-h:])-sum(c[:h]) == h+1,
                        ("margins", h, m, z, T))
                require((min_count(r, c, Q, h) <= p) == target,
                        ("reduction", h, m, z, p, T))
                residual_c = tuple(x-(M if j < g else 0) for j, x in enumerate(c))
                require((min_count(r[:-1], residual_c, a, 1) <= p) == target,
                        ("residual integer flow cuts", h, m, z, p, T))
                if target:
                    caps = tuple(r[i] if i in chosen else a[i] for i in range(n))
                    table = build_integer_table(r[:-1], residual_c, caps)
                    table.append((M,)*g+(0,)*(m-g))
                    require(tuple(map(sum, table)) == r
                            and tuple(map(sum, zip(*table))) == c
                            and tuple(i for i, row in enumerate(table)
                                      if sum(sorted(row)[-h:]) > Q[i]) == chosen,
                            ("constructed integer witness", h, m, z, p, T))
                count += 1
                yes += target
    require(0 < yes < count, "Need yes and no instances")
    print(f"PASS  {count} reductions with a falling aggregate share ({yes} integer witnesses)")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--snapshot", type=Path, help="check Saarland against eu27.csv")
    args = parser.parse_args()
    verify_examples()
    verify_curves()
    verify_reduction()
    if args.snapshot:
        check_saarland(args.snapshot)
