"""Offline regression checks. Run with python -B check_all_prefix_plan.py, without -O."""

import io
import json
from collections import defaultdict
from contextlib import redirect_stdout
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path
from random import Random
from unittest.mock import patch

if __package__:
    from .all_prefix_plan import Problem, base, construct, depth_two_plan, main, pieces, projection
else:
    from all_prefix_plan import Problem, base, construct, depth_two_plan, main, pieces, projection

fixed, separator = base.fixed, base.separator


def tables(c, R):
    return [x for x in product(*(range(b + 1) for b in c)) if sum(x) == R]


def direct(c, R, u, v):
    ix = range(len(c))
    pairs = list(combinations(ix, 2))
    labels = {
        x: (any(x[i] + x[j] > u for i, j in pairs)
            and any(c[i] + c[j] - x[i] - x[j] > v for i, j in pairs))
        for x in tables(c, R)
    }
    edges = []
    for x, passed in labels.items():
        if passed:
            continue
        for i, j in permutations(ix, 2):
            if x[j] and x[i] < c[i]:
                y = list(x)
                y[i] += 1
                y[j] -= 1
                if labels[tuple(y)]:
                    edges.append((x, (min(i, j), max(i, j))))
    return labels, edges


def by_witness(c, R, u, v):
    ix = range(len(c))
    choices = list(combinations(ix, 2))
    with_q = defaultdict(set)
    for x in tables(c, R):
        if max(x[r]+x[s] for r, s in choices) != u:
            continue
        for i, j, a in permutations(ix, 3):
            if x[i]+x[a] != u or x[i] == c[i] or not x[j]:
                continue
            y = [b-w for b, w in zip(c, x)]
            y[i] -= 1
            y[j] += 1
            for Y in choices:
                if sum(y[k] for k in Y) > v:
                    for q in ix:
                        if q not in (i, j):
                            with_q[q, i, j, a, Y].add(x[q])
    count = 0
    for i, j, a in permutations(ix, 3):
        for q in ix:
            if q in (i, j):
                continue
            for Y in choices:
                part = projection(c, R, u, v, q, i, j, a, Y)
                got = set() if part is None else set(range(part[0], part[1]+1))
                assert got == with_q.get((q, i, j, a, Y), set()), (c, R, u, v, q, i, j, a, Y)
                count += 1
    return count, len(with_q)


def groups(rows, cols):
    out = defaultdict(list)
    for x in rows:
        out[tuple(x[j] for j in cols)].append(x)
    return out


def tree(labels, m):
    @cache
    def cost(rows):
        if len({labels[x] for x in rows}) <= 1:
            return 0
        parts = [groups(rows, [j]) for j in range(m)]
        return 1+min(max(cost(tuple(r)) for r in p.values()) for p in parts if len(p) > 1)
    return cost(tuple(labels))


def check(c, R, u, v, project):
    problem = Problem(c, R, u, v)
    labels, edges = direct(c, R, u, v)
    m = len(c)
    ix = range(m)
    order = sorted(ix, key=lambda j: -c[j])
    def enough(rows, cols):
        return all(len({labels[x] for x in r}) == 1 for r in groups(rows, cols).values())
    P = next(n for n in range(m) if enough(labels, order[:n]))
    def shortest(rows, hidden):
        return next(n for n in range(len(hidden)+1)
                    if any(enough(rows, t) for t in combinations(hidden, n)))
    F = shortest(labels, ix)
    assert fixed(problem)[:2] == (F, P)
    totals = [1, 0, 0, 0, 0, 0, 0, 0, 0]
    d = tree(labels, m)
    if project:
        for r, t, w in ((R, u, v), (sum(c)-R, v, u)):
            count, nonempty = by_witness(c, r, t, w)
            totals[1] += count
            totals[2] += nonempty
        for q in ix:
            actual = {z: graph for lo, hi, graph in pieces(c, R, u, v, q)
                      for z in range(lo, hi+1)}
            assert actual.keys() == {x[q] for x in labels}
            for z, graph in actual.items():
                expected = {e for x, e in edges if q not in e and x[q] == z}
                direct_code = {(i, j) for i, j in combinations(ix, 2)
                               if q not in (i, j) and separator(problem, i, j, {q:z}) is not None}
                assert graph == expected == direct_code, (problem, q, z)
                totals[3] += 1
        assert (depth_two_plan(c, R, u, v) is not None) == (d <= 2)
    plan = construct(problem)
    assert plan.prefix == tuple(order[:P])
    if P >= 5:
        assert plan == base.construct(problem)
        totals[4] += 1
    elif F <= 3:
        assert len(plan.first_batch) == F
    else:
        assert P == F == 4
        roots = [q for q in order if all(shortest(part, [j for j in ix if j != q]) <= 2
                 for part in groups(labels, [q]).values())]
        assert plan.first_batch == ((roots[0],) if roots else plan.prefix)
    for ans, rows in groups(labels, plan.first_batch).items():
        first = dict(zip(plan.first_batch, ans))
        final = plan.second_batch(first)
        assert len(first) + len(final) <= min(P, d+1)
        assert not set(final).intersection(first)
        if plan.configuration is not None:
            b = plan.configuration.W[0]
            i = plan.prefix[-1]
            assert final == next(t for t in ((), (b,), (i,), (b, i)) if enough(rows, t))
        elif P <= 4:
            assert len(final) == shortest(rows, [j for j in ix if j not in first])
        for second, same in groups(rows, final).items():
            result = plan.decision(first, dict(zip(final, second)))
            assert all(labels[x] == result for x in same)
        k = 5 if P >= 5 else 7
        totals[k] += 1
        totals[k+1] += len(rows)
    return totals


def examples_and_errors():
    p = Problem((4, 3, 2, 2, 1), 3, 2, 5)
    plan = construct(p)
    assert plan.first_batch == (1,)
    assert [plan.second_batch({1:z}) for z in range(4)] == [(2, 3), (2, 3), (0,), ()]
    assert plan.decision({1:2}, {0:0}) and not plan.decision({1:2}, {0:1})
    assert plan.decision({1:3})
    for invalid in [lambda: construct(Problem((4, 3, 3, 2, 1), 4, 3, 7, 3)),
                    lambda: plan.second_batch({}),
                    lambda: plan.second_batch({1:0, 2:0}),
                    lambda: plan.second_batch({1:True}),
                    lambda: plan.second_batch({1:4}),
                    lambda: plan.decision({1:1}, {2:2, 3:1}),
                    lambda: plan.decision({1:0}, {2:1}),
                    lambda: plan.decision({1:3}, {0:0})]:
        try:
            invalid()
        except ValueError:
            continue
        raise AssertionError("Invalid input accepted")

    def run(*data):
        flags = ("--input", "--answers", "--second-answers")
        argv = [token for k in range(len(data)) for token in (flags[k], f"{k}.json")]
        output = io.StringIO()
        with patch.object(Path, "read_text", side_effect=[json.dumps(d) for d in data]), redirect_stdout(output):
            main(argv)
        return json.loads(output.getvalue())
    case = {"c":p.c, "R":p.R, "u":p.u, "v":p.v}
    assert run(case)["first_batch"] == [2]
    assert run(case, {"2":0})["second_batch"] == [3, 4]
    assert run(case, {"2":2}, {"1":0})["decision"] is True
    assert run(case, {"2":2}, {"1":1})["decision"] is False
    assert run(case, {"2":3})["second_batch"] == []
    constant = run({"c":[1, 1, 1], "R":1, "u":-1, "v":-1})
    assert constant["decision"] is True and constant["pivot"] is None
    assert run()["first_batch"] == [1, 3, 4]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    examples_and_errors()
    rng = Random(9203)
    examples = [((4, 3, 3, 2, 1), 5, 4, 5), ((4, 3, 3, 2, 2, 1, 1), 6, 5, 5),
                ((1, 2, 3, 4, 1, 3, 2), 10, 5, 5), ((3, 3, 3, 3, 3, 3, 2), 9, 5, 5),
                ((1, 2, 2, 2, 2, 2), 3, 2, -1), ((1, 2, 2, 2, 2, 2), 4, -1, 3),
                ((2, 2, 2, 2, 2, 2), 5, 2, 3), ((4, 3, 2, 2, 1), 3, 2, 5),
                ((3, 2, 2, 2, 1), 4, 2, 3), ((1, 2, 3, 2, 4), 9, 5, 2),
                ((1, 1, 1), 1, -1, -1)]
    for _ in range(55):
        c = tuple(rng.randint(1, 4) for i in range(rng.randint(3, 6)))
        R = rng.randint(1, sum(c)-1)
        x = rng.choice(tables(c, R))
        y = [b-w for b, w in zip(c, x)]
        u, v = (sum(sorted(z)[-2:])-rng.randrange(2) for z in (x, y))
        examples.append((c, R, rng.choice([u, u, u, -1]), v))
    totals = [0]*9
    for example in examples:
        totals = [a+b for a, b in zip(totals, check(*example, project=True))]
    print("settings, witness candidates, nonempty projections, reply graphs, "
          "P>=5 settings, P>=5 branches, P>=5 rows, P<=4 branches, P<=4 rows")
    print(*totals)
    scale = 10**60
    c = (4*scale, 3*scale, 3*scale, 2*scale, scale)
    assert depth_two_plan(c, 5*scale, 5*scale-1, 6*scale-1) is None
    assert len(construct(Problem(c, 5*scale, 5*scale-1, 6*scale-1)).prefix) == 4
    print("Large-integer smoke test passed.")
