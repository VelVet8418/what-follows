"""Offline checks for questions.py. The small-table oracle uses no water filling."""
from collections import defaultdict
from itertools import combinations, combinations_with_replacement, product
import unittest

if __package__:
    from .questions import Audit, eurostat_report, summarize, water_fill
else:
    from questions import Audit, eurostat_report, summarize, water_fill


def top_count(row, h):
    # Independent definition via subsets, including fixed and unobserved cells.
    return max(sum(s) for s in combinations(row, h))


def rises(previous, now, h):
    return top_count(now, h) * sum(previous) > top_count(previous, h) * sum(now)


def all_tables(n, m, mass):
    # Place indistinguishable units in n*m cells, then partition by both margins.
    buckets = defaultdict(list)
    for places in combinations_with_replacement(range(n * m), mass):
        table = tuple(tuple(places.count(i * m + j) for j in range(m)) for i in range(n))
        rows = tuple(map(sum, table))
        if min(rows):
            buckets[rows, tuple(map(sum, zip(*table)))].append(table)
    return buckets.values()


def masks(m):
    return [s for k in range(m + 1) for s in combinations(range(1, m + 1), k)]


class TestIntegerTables(unittest.TestCase):
    def test_every_fill_is_simultaneously_minimal(self):
        for limits in product(range(4), repeat=4):
            by_mass = defaultdict(list)
            for row in product(*(range(v + 1) for v in limits)):
                by_mass[sum(row)].append(row)
            for mass, rows in by_mass.items():
                fill = water_fill(mass, limits)
                self.assertIn(fill, rows)
                for h in range(1, 5):
                    self.assertEqual(top_count(fill, h), min(top_count(x, h) for x in rows))

    def test_disclosures_against_all_completions(self):
        # All positive-row tables of total 4 in both shapes, every column mask.
        checked = 0
        for n, m in [(2, 4), (3, 3)]:
            old = tuple((i + 1,) + (1,) * (m - 1) for i in range(n))
            subsets = masks(m)
            for bucket in all_tables(n, m, 4):
                for actual in bucket:
                    compatible = {
                        s: [table for table in bucket
                            if all(x[j - 1] == y[j - 1]
                                   for x, y in zip(actual, table) for j in s)]
                        for s in subsets
                    }
                    for h in range(1, m + 1):
                        checked += 1
                        audit = Audit(old, actual, h)
                        forced = {}
                        for s, tables in compatible.items():
                            low = audit.minimum_counts(s)
                            forced[s] = set()
                            for i in range(n):
                                self.assertEqual(low[i + 1], min(top_count(t[i], h) for t in tables))
                                nonrises = [t for t in tables if not rises(old[i], t[i], h)]
                                witness = audit.counterexample(i + 1, s)
                                if nonrises:
                                    self.assertIn(witness, nonrises)
                                    self.assertEqual(top_count(witness[i], h), low[i + 1])
                                else:
                                    self.assertIsNone(witness)
                                    forced[s].add(i + 1)
                        for targets in (tuple(range(1, n + 1)), (1,)):
                            problem = Audit(old, actual, h, targets)
                            for known in ((), (2,)):
                                winning = [extra for extra in subsets
                                           if set(extra).isdisjoint(known)
                                           and set(targets) <= forced[tuple(sorted(extra + known))]]
                                shortest = tuple(x for x in winning if len(x) == len(winning[0]))
                                self.assertEqual(problem.minimum_questions(known), shortest)
        self.assertEqual(checked, 260 * 4 + 162 * 3)

    def test_exact_thresholds_and_zero_rows(self):
        x = 10**40
        audit = Audit([[x, x], [0, 0]], [[x + 1, x - 1], [0, 0]], 1, [1])
        self.assertEqual(audit.caps, {1: x})
        self.assertEqual(audit.minimum_questions(), ((),))
        self.assertEqual(audit.minimum_questions([1, 2]), ((),))
        same = summarize([[1, 1]], [[2, 2]], 1)
        self.assertIsNone(same["minimum_extra_columns"])
        self.assertEqual(same["all_shortest_sets"], ())
        self.assertEqual(Audit([[1]], [[1]], 1).minimum_questions(), ())
        self.assertEqual(water_fill(0, ()), ())

    def test_bad_arguments(self):
        for mass, limits in [(1, []), (1, [True]), (2.0, [3]), (-1, [1]), (3, [1, 1])]:
            with self.assertRaises(ValueError):
                water_fill(mass, limits)
        for bad in [([], []), ([[1, 2]], [[1]]), ([[1, 2]], [[1, -1]]),
                    ([[1, 2]], [[1, 0.0]]), ([[1, 2]], [[1, True]]),
                    ([[0, 0]], [[1, 1]]), ([[1, 0]], [[0, 0]]),
                    ([[1, 2]], [[1, 2]], True), ([[1, 2]], [[1, 2]], 3),
                    ([[1, 2]], [[1, 2]], 1, []), ([[1, 2]], [[1, 2]], 1, [2])]:
            with self.assertRaises(ValueError):
                Audit(*bad)
        audit = Audit([[1, 2]], [[1, 2]], 1)
        for bad in [[True], [1, 1], [0], [3]]:
            with self.assertRaises(ValueError):
                audit.minimum_questions(bad)
        with self.assertRaises(ValueError):
            audit.counterexample(2)


class TestFrozenEurostat(unittest.TestCase):
    def test_complete_list(self):
        expected = {
            ("BE31", 2023, 2024): ((5, 6, 7, 8), (5, 7, 8, 9), (5, 7, 8, 10)),
            ("DE72", 2024, 2025): ((6, 7, 8),),
            ("DEC0", 2024, 2025): ((6, 7, 8),),
            ("ES64", 2024, 2025): ((5, 7, 8, 9), (6, 7, 8, 9), (7, 8, 9, 10)),
            ("FRF1", 2023, 2024): ((7, 8, 12),),
            ("PL2", 2023, 2025): ((7, 8, 12), (8, 10, 12)),
        }
        results = eurostat_report()
        self.assertEqual(len(results), len(expected))
        actual = {(r["geo"], *r["years"]): r["all_shortest_sets"] for r in results}
        self.assertEqual(actual, expected)
        for row in results:
            self.assertEqual(row["minimum_extra_columns"], len(row["all_shortest_sets"][0]))
            for i in row["group_numbers"]:
                self.assertGreater(row["minimum_counts_at_first_set"][i], row["nonrise_caps"][i])

    def test_all_six_short_certificates_and_competing_witnesses(self):
        # On this snapshot, every shortest success can be checked directly by
        # a disclosed pair per group. This need not hold on other data.
        if __package__:
            from .series import read
        else:
            from series import read
        db, _ = read()
        passed, refuted = 0, 0
        for record in eurostat_report():
            parent, groups = record["geo"], record["group_order"]

            def rows(y):
                return tuple(db[g, y, "FOR"] if parent == "PL2" else db[parent, y, g]
                             for g in groups)

            old, now = map(rows, record["years"])
            audit = Audit(old, now)
            for size in range(record["minimum_extra_columns"] + 1):
                for asked in combinations(range(1, 13), size):
                    if asked in record["all_shortest_sets"]:
                        for b, x in zip(old, now):
                            pair = top_count([x[j - 1] for j in asked], 2)
                            self.assertGreater(pair * sum(b), top_count(b, 2) * sum(x))
                        passed += 1
                    else:
                        for i in range(len(groups)):
                            alt = audit.counterexample(i + 1, asked)
                            if alt is not None:
                                break
                        self.assertIsNotNone(alt)
                        self.assertTrue(all(type(x) is int and x >= 0 for r in alt for x in r))
                        self.assertEqual(tuple(map(sum, alt)), tuple(map(sum, now)))
                        self.assertEqual(tuple(map(sum, zip(*alt))), tuple(map(sum, zip(*now))))
                        self.assertTrue(all(x[j - 1] == y[j - 1]
                                            for x, y in zip(alt, now) for j in asked))
                        self.assertFalse(rises(old[i], alt[i], 2))
                        refuted += 1
        self.assertEqual((passed, refuted), (11, 2773))

    def test_july_does_not_name_a_group(self):
        if __package__:
            from .one_cell import saar
        else:
            from one_cell import saar
        before, after = saar()
        audit = Audit(before[1:], after[1:])
        self.assertEqual(audit.minimum_questions([7]), ((6, 8),))
        for i in [1, 2]:
            table = audit.counterexample(i, [7])
            self.assertFalse(rises(before[i], table[i - 1], 2))
            self.assertTrue(rises(before[3 - i], table[2 - i], 2))
            self.assertEqual(tuple(map(sum, table)), tuple(map(sum, after[1:])))
            self.assertEqual(tuple(map(sum, zip(*table))), after[0])
            self.assertEqual(tuple(r[6] for r in table), tuple(r[6] for r in after[1:]))


if __name__ == "__main__":
    unittest.main()
