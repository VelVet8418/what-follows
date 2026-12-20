"""Cross-check using the full finite set of rows and every observation mask."""

from collections import defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement, product
import unittest

from frontier import (Problem, adaptive, certificates, family, first_replies, fixed, resolve,
                      separator, two_rounds)


def row_peaks(c, h, h_y=None):
    """Group by row total. Compute peaks by trying every h-subset."""
    groups = defaultdict(dict)
    sets = list(combinations(range(len(c)), h))
    other_sets = list(combinations(range(len(c)), h_y if h_y is not None else h))
    for row in product(*(range(cap + 1) for cap in c)):
        r = sum(row)
        if r == 0 or r == sum(c):
            continue
        a = max(sum(row[k] for k in subset) for subset in sets)
        b = max(sum(c[k] - row[k] for k in subset) for subset in other_sets)
        groups[r][row] = a, b
    return groups


def tiny_problems():
    # Permute neither columns nor rows. Capacities are listed in ascending order.
    for n, limit in ((3, 3), (4, 2), (5, 2)):
        for c in combinations_with_replacement(range(1, limit + 1), n):
            for h in range(2, n):
                for r, profiles in row_peaks(c, h).items():
                    us = {a for a, _ in profiles.values()} | {0}
                    vs = {b for _, b in profiles.values()} | {0}
                    for u, v in product(sorted(us), sorted(vs)):
                        yield Problem(c, r, u, v, h), profiles


def oracle_tree(labels):
    """Retain all consistent rows, all named coordinates and every possible reply."""
    @cache
    def solve(rows, unasked):
        if len({labels[x] for x in rows}) == 1:
            return 0, ()
        costs = {}
        for j in unasked:
            blocks = defaultdict(list)
            for x in rows:
                blocks[x[j]].append(x)
            rest = tuple(i for i in unasked if i != j)
            costs[j] = 1 + max(solve(tuple(block), rest)[0] for block in blocks.values())
        depth = min(costs.values())
        return depth, tuple(j for j in unasked if costs[j] == depth)

    return solve(tuple(labels), tuple(range(len(next(iter(labels))))))


class CrossCheck(unittest.TestCase):
    def check_problem(self, p, profiles):
        labels = {x: a > p.u and b > p.v for x, (a, b) in profiles.items()}
        m = len(p.c)
        order = sorted(range(m), key=lambda k: -p.c[k])
        shortest = defaultdict(list)
        works = set()
        for size in range(m + 1):
            for subset in combinations(range(m), size):
                buckets = defaultdict(list)
                for x in labels:
                    buckets[tuple(x[j] for j in subset)].append(x)
                sufficient = True
                for replies, rows in buckets.items():
                    values = {labels[x] for x in rows}
                    expected = values.pop() if len(values) == 1 else None
                    self.assertIs(resolve(p, dict(zip(subset, replies))), expected)
                    if expected is None:
                        sufficient = False
                    else:
                        for x in rows:
                            if not shortest[x] or len(shortest[x][0]) == size:
                                shortest[x].append(subset)
                if sufficient:
                    works.add(subset)

        f, prefix, classes = fixed(p)
        self.assertEqual(f, min(map(len, works)))
        self.assertEqual(prefix, min(k for k in range(m + 1)
                                     if tuple(sorted(order[:k])) in works))
        for i, j in combinations(range(m), 2):
            rest = tuple(k for k in range(m) if k not in (i, j))
            pair = separator(p, i, j)
            self.assertEqual(pair is None, rest in works)
            self.assertEqual(any(i in g and j in g for g in classes), rest in works)
            if pair is not None:
                no, yes = pair
                self.assertFalse(labels[no])
                self.assertTrue(labels[yes])
                self.assertEqual([abs(a - b) for a, b in zip(no, yes)],
                                 [int(k in (i, j)) for k in range(m)])
        for x in labels:
            self.assertEqual(certificates(p, x), tuple(shortest[x]))
        tree = oracle_tree(labels)
        self.assertEqual(adaptive(p), tree)
        self.assertLessEqual(prefix - tree[0], max(p.h, p.h_y))
        return max(len(sets[0]) for sets in shortest.values())

    def test_tiny_integer_boxes(self):
        for p, profiles in tiny_problems():
            with self.subTest(problem=p):
                self.check_problem(p, profiles)

    def test_seven_month_example(self):
        p = family()
        profiles = row_peaks(p.c, p.h)[p.R]
        self.assertEqual(self.check_problem(p, profiles), 2)
        self.assertEqual(fixed(p)[:2], (5, 5))
        self.assertEqual(adaptive(p), (3, (0,)))

    def test_more_examples(self):
        for p in [Problem((3, 2, 2, 1), 3, 2, 3),
                  Problem((2, 1, 3, 3), 3, 2, 4),
                  Problem((3, 2, 1, 4, 1, 2), 5, 4, 6, 3),
                  Problem((2, 1, 2, 3, 2, 2), 7, 5, 4, 4),
                  Problem((6, 5, 4, 3, 2), 8, 4, 8)]:
            with self.subTest(problem=p):
                self.check_problem(p, row_peaks(p.c, p.h)[p.R])
        # A shortest fixed list need not be a prefix by column total.
        self.assertEqual(fixed(Problem((3, 2, 2, 1), 3, 2, 3))[:2], (2, 3))

    def test_larger_families(self):
        for h, q in ((2, 3), (2, 7), (3, 3)):
            p = family(q, h)
            self.assertEqual(fixed(p)[0], q + h + 1)
            self.assertEqual(adaptive(p)[0], q + 1)
        mixed = Problem((4, 3, 3, 3, 2, 2, 2, 1, 1, 1), 6, 5, 8, 2, 3)
        self.assertEqual((fixed(mixed)[0], adaptive(mixed)[0]), (7, 4))

    def test_two_rounds_and_conditional_fixed_lists(self):
        for p in (Problem((4, 3, 3, 2, 1), 5, 4, 5),
                  Problem((1, 2, 1, 3, 2), 5, 3, 3, 2, 3),
                  Problem((3, 2, 2, 1, 1), 4, 3, 3, 3, 2), family()):
            profiles = row_peaks(p.c, p.h, p.h_y)[p.R]
            labels = {x: a > p.u and b > p.v for x, (a, b) in profiles.items()}
            indices = tuple(range(len(p.c)))
            bound = len(indices) - 1
            for k in range(len(indices) - 1):
                for first in combinations(indices, k):
                    buckets = defaultdict(list)
                    for x in labels:
                        buckets[tuple(x[j] for j in first)].append(x)
                    self.assertEqual(set(buckets), {tuple(a[j] for j in first)
                                                    for a in first_replies(p, first)})
                    left = tuple(j for j in indices if j not in first)
                    worst = 0
                    for replies, rows in buckets.items():
                        def enough(second):
                            outputs = defaultdict(set)
                            for x in rows:
                                outputs[tuple(x[j] for j in second)].add(labels[x])
                            return all(len(options) == 1 for options in outputs.values())

                        extra = next(n for n in range(len(left))
                                     if any(enough(second) for second in combinations(left, n)))
                        if len(indices) <= 5 or k < 2:
                            self.assertEqual(fixed(p, dict(zip(first, replies)))[0], extra)
                        worst = max(worst, extra)
                    bound = min(bound, k + worst)
            self.assertEqual(two_rounds(p)[0], bound)
            if p.h != p.h_y:
                self.check_problem(p, profiles)

    def test_two_round_gap(self):
        for q in (1, 2, 3):
            p = Problem((4, 3, 3) + (2,) * q + (1,), 5, 4, 5)
            self.assertEqual((fixed(p)[0], two_rounds(p)[0], adaptive(p)[0]),
                             (q + 3, q + 3, q + 2))

    def test_positive_reversal(self):
        p = Problem((23, 17, 17, 11, 11, 5, 5), 34, 28, 28)
        x = (1, 16, 13, 1, 1, 1, 1)
        self.assertEqual(fixed(p)[0], 5)
        self.assertEqual(two_rounds(p), (3, (0,)))
        self.assertTrue(p.decision(x))
        self.assertEqual(certificates(p, x), ((1, 2),))

    def test_validation(self):
        with self.assertRaises(ValueError):
            Problem((1, 0, 2), 1, 0, 0)
        with self.assertRaises(ValueError):
            Problem((1, 1, 2), True, 0, 0)
        with self.assertRaises(ValueError):
            resolve(family(), {0: 4, 1: 3})
        with self.assertRaises(ValueError):
            certificates(family(), (4, 0, 0, 0, 0, 0, 0))


if __name__ == "__main__":
    unittest.main()
