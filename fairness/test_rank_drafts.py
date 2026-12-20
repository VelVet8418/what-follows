"""Checks for rank_drafts.py. Run with python -B test_rank_drafts.py."""
from itertools import permutations, product
from math import factorial, prod
from random import Random
import unittest
from rank_drafts import classify, count_words, find_word, worst_arc, replay


def exhaustive_rankings(word, i, j, row, h):
    """No position result or recurrence is used here. Fix time labels for goods."""
    m = len(row)
    own = [t for t, a in enumerate(word) if a == i]
    other = [t for t, a in enumerate(word) if a == j]
    best = None
    for values in permutations(row):
        if any(values[t] != max(values[t:]) for t in own):
            continue
        kept = sorted(values[t] for t in other)[h:]
        diff = sum(kept) - sum(values[t] for t in own)
        best = diff if best is None else max(best, diff)
    return best


def shifted_count(n, m, c):
    s, k = 2*n-m, m-n
    if k == 1:
        return factorial(n)
    if c < s:
        return 0
    return factorial(n)*prod(min(2*t-1, c-s+1) for t in range(1, k+1))


class DraftTests(unittest.TestCase):
    def test_independent_worst_arc(self):
        cases = 0
        for m in range(1, 6):
            for word in product((1, 2, 3), repeat=m):
                for row in (tuple(range(m, 0, -1)),
                            tuple(2**j for j in range(m, 0, -1))):
                    for h in range(3):
                        defect, rank = worst_arc(word, 1, 2, row, h)
                        self.assertEqual(defect, exhaustive_rankings(word, 1, 2, row, h))
                        if h == 1:
                            own, kept, _ = replay(word, 1, 2, row, rank)
                            self.assertEqual(defect, kept-own)
                        cases += 1
        print(f"Exhaustive observer-ranking comparisons with DP: {cases}")

    def test_random_worst_arc(self):
        rng = Random(2077)
        for _ in range(200):
            m = rng.choice([6, 7])
            row = tuple(sorted(rng.sample(range(1, 120), m), reverse=True))
            word = tuple(rng.randrange(1, 4) for _ in range(m))
            h = rng.randrange(4)
            defect, _ = worst_arc(word, 1, 2, row, h)
            self.assertEqual(defect, exhaustive_rankings(word, 1, 2, row, h))

    def test_classify_and_replay(self):
        cases = 0
        for n in (2, 3):
            for m in range(n+1, 2*n+1):
                borda = tuple(range(m, 0, -1))
                steep = (100, 62, 41) + tuple(range(m-3, 0, -1))
                flat = tuple(range(2*m, m, -1))
                profiles = ([borda]*n, [steep]*n, [flat]*n, [steep, flat, borda][:n])
                for rows in profiles:
                    accepted = 0
                    for word in product(range(1, n+1), repeat=m):
                        w = classify(word, rows)
                        dp_ok = all(worst_arc(word, i, j, rows[i-1])[0] <= 0
                                    for i, j in permutations(range(1, n+1), 2))
                        self.assertEqual(w is None, dp_ok)
                        if w is None:
                            accepted += 1
                        else:
                            own, kept, _ = replay(word, w.observer, w.target,
                                                  rows[w.observer-1], w.observer_ranking)
                            self.assertGreater(kept, own)
                        cases += 1
                    if len(set(rows)) == 1:
                        self.assertEqual(accepted, count_words(n, rows[0]))
                        self.assertEqual(bool(accepted), find_word(n, rows[0]) is not None)
        print(f"Position test vs. complete-graph DP, with failed words replayed: {cases}")

    def test_matching_count(self):
        rng = Random(2718)
        cases = 0
        for n in range(2, 9):
            for m in range(n+1, 2*n+1):
                for _ in range(14):
                    row = tuple(sorted(rng.sample(range(1, 500), m), reverse=True))
                    if row[1]+row[2] <= row[0]:
                        continue
                    b = 2*n-m+1

                    def count(positions):
                        if not positions:
                            return 1
                        first, *rest = positions
                        return sum(count(rest[:k]+rest[k+1:]) for k,t in enumerate(rest)
                                   if first == b or row[first-1]+row[t-1] >= row[0])

                    total = factorial(n)*count(list(range(b, m+1)))
                    self.assertEqual(total, count_words(n, row))
                    word = find_word(n, row)
                    self.assertEqual(bool(total), word is not None)
                    if word:
                        self.assertIsNone(classify(word, [row]*n))
                    cases += 1
        print(f"Independent recursive pairing counts: {cases}")

    def test_shifted_borda(self):
        cases = 0
        for n in range(2, 20):
            for m in range(n+1, 2*n+1):
                for c in (1, 2, 3, n, 3*n):
                    row = tuple(range(m+c-1, c-1, -1))
                    self.assertEqual(count_words(n, row), shifted_count(n, m, c))
                    cases += 1
        print(f"Shifted-Borda formula comparisons: {cases}")

    def test_sparse_exceptions(self):
        cases = 0
        for n in range(2, 9):
            for m in range(n+2, 2*n+1):
                s = 2*n-m
                steep = tuple(3**(m-r) for r in range(1, m+1))
                flat = tuple(2*m+1-r for r in range(1, m+1))
                word = (tuple(range(1, s+2)) +
                        tuple(i for i in range(s+2,n) for _ in range(2)) + (n,n,n))
                allowed = [steep]*s + [flat]*(n-s)
                witness = classify(word, allowed)
                self.assertEqual(witness.observer, s+1)
                beyond = [steep]*(s+1) + [flat]*(n-s-1)
                with self.assertRaises(ValueError):
                    classify(word, beyond)
                self.assertTrue(all(worst_arc(word,i,j,beyond[i-1])[0] <= 0
                                    for i,j in permutations(range(1,n+1),2)))
                cases += 1
        print(f"Sharp sparse-exception boundary examples: {cases}")

    def test_boundaries(self):
        with self.assertRaises(ValueError):
            classify([1,2,2,2], [(5,3,2,1)]*2)
        self.assertTrue(all(worst_arc((1,2,2,2), i, j, (5,3,2,1))[0] <= 0
                            for i, j in ((1,2), (2,1))))
        with self.assertRaises(ValueError):
            classify([1,2,3,2,3], [(6,5,5,4,1)]*3)
        with self.assertRaises(ValueError):
            classify([1,2,3,2,3], [(6,5,4,3,0)]*3)
        with self.assertRaises(ValueError):
            classify([1,2,4,2,3], [(6,5,4,3,1)]*3)
        self.assertIsNone(find_word(3, (100, 62, 41, 4, 3, 2)))
        self.assertIsNone(classify((3,1,2,2,1),
                            [(100,65,39,30,24), (100,93,80,45,20), (5,4,3,2,1)]))


if __name__ == "__main__":
    unittest.main(verbosity=2)
