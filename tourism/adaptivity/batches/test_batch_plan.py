"""Independent small-box oracles for the polynomial two-batch construction."""
import io
import json
import sys
import unittest
from collections import Counter, defaultdict
from contextlib import redirect_stderr, redirect_stdout
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
from tempfile import TemporaryDirectory

if __package__:
    from . import batch_plan as bp
else:
    import batch_plan as bp


def tables(c):
    pairs = tuple(combinations(range(len(c)), 2))
    groups = defaultdict(dict)
    for x in product(*(range(cap+1) for cap in c)):
        if not 0 < sum(x) < sum(c):
            continue
        a = max(x[i]+x[j] for i, j in pairs)
        b = max(c[i]-x[i]+c[j]-x[j] for i, j in pairs)
        groups[sum(x)][x] = a, b
    return groups


def partition(rows, columns):
    out = defaultdict(list)
    for x in rows:
        out[tuple(x[i] for i in columns)].append(x)
    return out


def sufficient(labels, rows, questions):
    return all(len({labels[x] for x in block}) == 1
               for block in partition(rows, questions).values())


def depth(labels):
    """Unrestricted minimax over explicit surviving rows and named columns."""
    @cache
    def solve(rows, available):
        if len({labels[x] for x in rows}) == 1:
            return 0
        return min(1+max(solve(tuple(block), tuple(j for j in available if j != i))
                         for block in partition(rows, (i,)).values())
                   for i in available)

    ans = solve(tuple(labels), tuple(range(len(next(iter(labels))))))
    solve.cache_clear()
    return ans


def configurations(p, prefix, rows):
    """Read passing allocations directly, testing the possible unit move back."""
    E, pivot = prefix[:-1], prefix[-1]
    tail = tuple(j for j in range(len(p.c)) if j not in prefix)
    best = {}
    for x in rows:
        y = tuple(c-a for c, a in zip(p.c, x))
        for row, z, other, u, v in (("x", x, y, p.u, p.v), ("y", y, x, p.v, p.u)):
            t = z[pivot]-1
            if t < 1 or not any(z[j] < min(t, p.c[j]) for j in tail):
                continue
            for a in E:
                if z[a] < t or z[a]+z[pivot] != u+1:
                    continue
                if any(z[j] > t for j in range(len(p.c)) if j not in (a, pivot)):
                    continue
                for b, d in combinations((i for i in E if i != a), 2):
                    if other[b]+other[d] > v:
                        key = row, a, (b, d)
                        best[key] = max(t, best.get(key, 0))
    return best


def all_branches(plan, labels):
    """Check all feasible transcripts against decisions from direct peak sums."""
    counts = Counter()
    first = plan.first_batch
    cfg = plan.configuration
    if cfg is None:
        options = [()]
    else:
        b, pivot = cfg.W[0], plan.prefix[-1]
        options = [(), (b,), (pivot,), (b, pivot)]
    for values, block in partition(labels, first).items():
        known = dict(zip(first, values))
        second = plan.second_batch(known)
        expected = next(s for s in options if sufficient(labels, block, s))
        if expected != second:
            raise AssertionError((plan, known, second, expected))
        counts[second] += 1
        for replies, subgroup in partition(block, second).items():
            result = plan.decision(known, dict(zip(second, replies)))
            if {labels[x] for x in subgroup} != {result}:
                raise AssertionError((plan, known, replies, subgroup, result))
    return counts


def check(p, peaks):
    labels = {x: a > p.u and b > p.v for x, (a, b) in peaks.items()}
    order = tuple(sorted(range(len(p.c)), key=lambda i: (-p.c[i], i)))
    P = next(k for k in range(len(order)) if sufficient(labels, labels, order[:k]))
    if P < 5:
        try:
            bp.construct(p)
        except ValueError as error:
            if f"P={P}" in str(error):
                return None
            raise
        raise AssertionError(("Unexpected support below P=5", p, P))
    plan = bp.construct(p)
    if plan.prefix != order[:P]:
        raise AssertionError((p, P, plan))
    possible = configurations(p, order[:P], labels)
    actual = tuple(bp._configurations(p, plan.prefix))
    if (len(actual) != len(possible) or
            {(q.row, q.a, q.W): q.t for q in actual} != possible or
            plan.configuration != next(iter(actual), None)):
        raise AssertionError((p, actual, possible))
    counts = all_branches(plan, labels)
    D = depth(labels)
    cost = len(plan.first_batch)+max(map(len, counts))
    if not D <= cost <= min(D+1, P):
        raise AssertionError((p, plan, counts, cost, D))
    return D, cost, counts


class BatchPlanTests(unittest.TestCase):
    def test_all_six_columns_with_totals_one_or_two(self):
        tested = applicable = no_config = both = branches = rows = 0
        for c in combinations_with_replacement((1, 2), 6):
            caps = range(sum(c[-2:]))
            for R, peaks in tables(c).items():
                for u, v in product(caps, repeat=2):
                    p = bp.Problem(c, R, u, v)
                    tested += 1
                    result = check(p, peaks)
                    if result is None:
                        continue
                    applicable += 1
                    _, _, counts = result
                    no_config += bp.construct(p).configuration is None
                    both += any(len(k) == 2 for k in counts)
                    branches += sum(counts.values())
                    rows += len(peaks)
        self.assertEqual((tested, applicable, no_config, both), (794, 108, 4, 104))
        self.assertEqual((branches, rows), (2996, 10216))

    def test_seven_months_and_other_orders(self):
        for c in [(4, 3, 3, 2, 2, 1, 1), (2, 3, 1, 4, 2, 3, 1)]:
            t = tables(c)
            for R in (6, sum(c)-6):
                p = bp.Problem(c, R, 5, 5)
                D, cost, counts = check(p, t[R])
                self.assertEqual((D, cost), (3, 4))
                self.assertEqual(set(map(len, counts)), {0, 1})
                self.assertEqual(sorted(counts.values()), [1, 1, 48])
                plan = bp.construct(p)
                q = plan.configuration
                self.assertEqual(q.row, "x" if R == 6 else "y")
                self.assertEqual(set(counts), {(), (q.W[0],), (plan.prefix[-1],)})
                swap = bp.Configuration(q.row, q.a, q.W[::-1], q.t)
                alt = bp.Plan(p, plan.prefix, swap)
                labels = {x: a > 5 and b > 5 for x, (a, b) in t[R].items()}
                self.assertEqual(max(map(len, all_branches(alt, labels))), 1)

    def test_larger_capacities(self):
        for c, r, u, v in [((5, 4, 4, 3, 3, 2, 1), 8, 7, 7),
                            ((5, 5, 3, 2, 2, 1, 1), 5, 3, 8),
                            ((4, 3, 3, 2, 2, 1), 5, 4, 5),
                            ((3, 2, 2, 2, 2, 1), 4, 3, -1)]:
            with self.subTest(c=c, r=r):
                self.assertIsNotNone(check(bp.Problem(c, r, u, v), tables(c)[r]))

    def test_full_prefix_when_no_configuration(self):
        p = bp.Problem((2,)*6, 5, 2, 3)
        plan = bp.construct(p)
        self.assertIsNone(plan.configuration)
        self.assertEqual(plan.first_batch, (0, 1, 2, 3, 4))
        answers = dict(enumerate((2, 2, 1, 0, 0)))
        self.assertEqual(plan.second_batch(answers), ())
        self.assertTrue(plan.decision(answers))

    def test_large_integers(self):
        k = 10**50+3
        c = tuple(k*x for x in (4, 3, 3, 2, 2, 1, 1))
        plan = bp.construct(bp.Problem(c, 6*k, 6*k-1, 6*k-1))
        self.assertEqual(plan.configuration.t, 2*k-1)
        first = {0: 4*k, 2: 0, 3: 0}
        self.assertEqual(plan.second_batch(first), (4,))
        self.assertTrue(plan.decision(first, {4: 2*k}))
        self.assertFalse(plan.decision(first, {4: 2*k-1}))

    def test_saarland(self):
        source = Path(sys.modules[bp.fixed.__module__].__file__).resolve().parents[1]
        data = bp._read(source / "saarland.json")
        p = bp._saarland(data)
        self.assertEqual((p.R, p.u, p.v), (2007241, 443043, 137871))
        plan = bp.construct(p)
        self.assertEqual(len(plan.prefix), 11)
        self.assertEqual(plan.first_batch, (7, 5, 4, 9, 8, 3, 10, 2, 11))
        cases = ((data["published_2025"][1], True),
                 (data["hypothetical_2025"]["swap_12000"][1], False))
        for row, answer in cases:
            first = {i: row[i] for i in plan.first_batch}
            second = plan.second_batch(first)
            self.assertEqual(second, (6, 1))
            self.assertIs(plan.decision(first, {i: row[i] for i in second}), answer)

    def test_reject_invalid_transcripts(self):
        p = bp.Problem((4, 3, 3, 2, 2, 1, 1), 6, 5, 5)
        plan = bp.construct(p)
        first = {0: 4, 2: 0, 3: 0}
        for replies in [{}, {**first, 1: 0}, {**first, 2: -1}, {**first, 2: True},
                        {**first, 0: 5}, {**first, 2: 3}, {**first, 2: 2.0}]:
            with self.assertRaises(ValueError):
                plan.second_batch(replies)
        for last in [None, {}, {4: True}, {4: 3}, {5: 1}, {4: 1, 5: 1}]:
            with self.assertRaises(ValueError):
                plan.decision(first, last)
        with self.assertRaises(ValueError):
            bp.construct(bp.Problem(p.c, p.R, p.u, p.v, 2, 3))

    def test_command_line(self):
        def cli(*args):
            output = io.StringIO()
            with redirect_stdout(output):
                bp.main(list(args))
            return json.loads(output.getvalue())

        def invalid(*args):
            with redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as error:
                bp.main(list(args))
            self.assertEqual(error.exception.code, 2)

        with TemporaryDirectory() as directory:
            source = Path(directory)/"problem.json"
            first = Path(directory)/"first.json"
            last = Path(directory)/"last.json"
            source.write_text('{"c":[4,3,3,2,2,1,1],"R":6,"u":5,"v":5}', encoding="utf-8")
            first.write_text('{"1":4,"3":0,"4":0}', encoding="utf-8")
            last.write_text('{"5":2}', encoding="utf-8")
            args = ("--input", str(source))
            self.assertEqual(cli(*args)["first_batch"], [1, 3, 4])
            self.assertEqual(cli(*args, "--answers", str(first))["second_batch"], [5])
            self.assertTrue(cli(*args, "--answers", str(first),
                                "--second-answers", str(last))["decision"])
            invalid(*args, "--second-answers", str(last))
            for text in ['{"1":4}', '{"1":4,"3":0,"4":0,"4":0}', '{"1":4,"3":0,"04":0}',
                         '{"1":4,"3":0,"4":false}', '[]', 'not json']:
                first.write_text(text, encoding="utf-8")
                invalid(*args, "--answers", str(first))
            for text in ['{}', '{"c":null,"R":6,"u":5,"v":5}',
                         '{"c":[1,1,2],"R":1.5,"u":0,"v":1}']:
                source.write_text(text, encoding="utf-8")
                invalid(*args)
                invalid("--saarland", str(source))


if __name__ == "__main__":
    unittest.main()
