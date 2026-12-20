"""Check the draft against sincere play on synthetic inputs, Python 3.10+.

Run python -B checks/independent_checks.py from fairness/. The only
project imports are the algorithms under test and the reduction generator.
All other dependencies are part of the Python standard library.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import permutations, product
from math import factorial, floor, prod
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from rank_drafts import classify, count_words, find_word, worst_arc
if __package__:
    from .verify_reduction import reduction
else:
    from verify_reduction import reduction


def require(condition, *data):
    if not condition:
        raise AssertionError(data)


def roles(word, observer, target):
    return tuple(-1 if owner == observer else 1 if owner == target else 0
                 for owner in word)


@lru_cache(maxsize=32768)
def play_tree(pattern, scores):
    """Exact maxima by number of deletions under direct sincere play.

    Good identities are the observer's ranks, not the times of acquisition.
    On the observer's turns the best remaining good is mandatory. Every other
    turn ranges over every remaining good. A path is realizable by giving each
    other agent that agent's selected sequence as the start of her ranking.
    The rest of that ranking can be arbitrary. This is the realization
    argument of Anholcer et al., Remark 2.4, and uses no interleaving lemma.
    """
    m = len(pattern)
    require(len(scores) == m)

    @lru_cache(None)
    def evaluate(mask):
        if mask == 0:
            return (0,)
        mover = pattern[m - mask.bit_count()]
        if mover == -1:
            first = mask & -mask
            value = scores[first.bit_length() - 1]
            return tuple(x - value for x in evaluate(mask ^ first))
        options = mask
        best = None
        while options:
            good = options & -options
            options ^= good
            branch = evaluate(mask ^ good)
            if mover == 1:
                v = scores[good.bit_length() - 1]
                # Keep, or delete. The kth entry deletes exactly k goods.
                branch = ((branch[0] + v,)
                          + tuple(max(b + v, a) for a, b in zip(branch, branch[1:]))
                          + (branch[-1],))
            best = branch if best is None else tuple(map(max, best, branch))
        return best

    result = evaluate((1 << m) - 1)
    evaluate.cache_clear()
    return result


def simulate(word, rows, profile):
    """Run fully specified independent rankings on named goods."""
    n, m = len(rows), len(word)
    free = set(range(1, m + 1))
    picks = [[] for _ in range(n)]
    for agent in word:
        good = next(g for g in profile[agent - 1] if g in free)
        picks[agent - 1].append(good)
        free.remove(good)
    values = [dict(zip(order, row)) for order, row in zip(profile, rows)]
    return picks, values


def replay_arc(word, row, i, j, h, ranking):
    identity = tuple(range(1, len(word) + 1))
    require(tuple(sorted(ranking)) == identity, ranking)
    n = max(max(word), i, j)
    profile = [identity] * n
    profile[i - 1] = ranking
    picks, values = simulate(word, [row] * n, profile)
    require(all(picks[x - 1] == [t for t, a in enumerate(word, 1) if a == x]
                for x in range(1, n + 1)), word, ranking, picks)
    own = sum(values[i - 1][g] for g in picks[i - 1])
    other = sorted(values[i - 1][g] for g in picks[j - 1])
    return sum(other[h:]) - own


def full_profiles(word, row):
    """Direct check of the tree oracle on tiny instances.

    A global permutation of the good names lets us fix agent 1's ranking.
    Agents 2 and 3 independently range over all rankings, including cases
    when either of them has no turn.
    """
    names = tuple(range(1, len(word) + 1))
    result = None
    for b, c in product(permutations(names), repeat=2):
        picks, values = simulate(word, [row] * 3, (names, b, c))
        own = sum(values[0][g] for g in picks[0])
        other = sorted(values[0][g] for g in picks[1])
        vector = tuple(sum(other[h:]) - own for h in range(len(other) + 1))
        result = vector if result is None else tuple(map(max, result, vector))
    return result


def check_defects():
    rng = Random(89730)
    cases = tiny = 0
    for m in range(1, 11):
        words = (product((1, 2, 3), repeat=m) if m <= 6 else
                 (tuple(rng.choices([1, 2, 3], k=m)) for _ in range(35)))
        rows = (tuple(range(m, 0, -1)),
                tuple(sorted(rng.sample(range(1, 3 ** m + m + 5), m), reverse=True)),
                tuple(Fraction(1, (t + 1) ** 2) for t in range(m)))
        for word in words:
            for index, row in enumerate(rows):
                answer = play_tree(roles(word, 1, 2), row)
                if m <= 4 and index == 1:
                    require(answer == full_profiles(word, row), word, row, answer)
                    tiny += 1
                for h in range(len(answer) + 1):
                    defect, ranking = worst_arc(word, 1, 2, row, h)
                    expected = answer[min(h, len(answer) - 1)]
                    actual = replay_arc(word, row, 1, 2, h, ranking)
                    require(defect == expected == actual, word, row, h, answer, ranking)
                    cases += 1
    print('Direct full-profile maxima on lengths 1..4:', tiny)
    print('Play-tree / interleaving / witness comparisons at lengths 1..10:', cases)


def universal_by_play(word, rows):
    for i, j in permutations(range(1, len(rows) + 1), 2):
        best = play_tree(roles(word, i, j), rows[i - 1])
        if best[min(1, len(best) - 1)] > 0:
            return False
    return True


def words_by_play(rows, check_position=True):
    n, m = len(rows), len(rows[0])
    result = set()
    for word in product(range(1, n + 1), repeat=m):
        yes = universal_by_play(word, rows)
        if check_position:
            failure = classify(word, rows)
            require((failure is None) == yes, rows, word, failure)
            if failure is not None:
                d = replay_arc(word, rows[failure.observer - 1], failure.observer,
                               failure.target, 1, failure.observer_ranking)
                require(d == failure.other_after_removal - failure.own_value > 0, failure)
        if yes:
            result.add(word)
    return result


def letters(word):
    return ''.join(chr(64 + x) for x in word)


def check_examples():
    a = (100, 64, 40, 30, 20, 10)
    c = (10, 9, 8, 7, 6, 5)
    accepted = sorted(map(letters, words_by_play((a, a, c))))
    require(accepted == ['ABBACC', 'ABBCAC', 'ABBCCA', 'BAABCC', 'BAACBC', 'BAACCB'])
    require(all(len(set(w[:3])) < 3 for w in accepted))
    print('Three-agent six-good example. Winners among 729:', *accepted)
    print('Winners among the 36 two-round orders:', 0)
    five = ((100, 65, 39, 30, 24), (100, 93, 80, 45, 20), (5, 4, 3, 2, 1))
    require((3, 1, 2, 2, 1) in words_by_play(five))
    cases = 0
    for n in (2, 3, 4):
        for m in range(n + 1, 2 * n + 1):
            if m == 8:
                continue
            s = 2 * n - m
            steep = tuple(3 ** (m - t) for t in range(1, m + 1))
            flat = tuple(2 * m + 1 - t for t in range(1, m + 1))
            borda = tuple(range(m, 0, -1))
            rows = (steep,) * n if m == n + 1 else ((steep,) * s + (flat,) * (n - s))
            for table in (rows, (borda,) * n):
                valid = words_by_play(table)
                if len(set(table)) == 1:
                    require(len(valid) == count_words(n, table[0]))
                    sample = find_word(n, table[0])
                    require((sample in valid) if valid else (sample is None))
                cases += n ** m
    print('Extra labelled-word checks with no gap needed, sparse rows or Borda:', cases)
    equality = ((5, 3, 2, 1), (4, 3, 2, 1))
    require((1, 2, 2, 2) in words_by_play(equality, check_position=False))
    print('Additional named examples CABBA and equality ABBB: pass')


def count_one_pass(n, row):
    """Product in the paper. Input assumed to satisfy the common-row theorem.

    Include the exempt first position b as a universal vertex. In the induced
    interval [b+j,m-1-j] every neighbor of the right endpoint is universal.
    Remove that endpoint and the left endpoint. The number of possible
    neighbors is the factor. The first failing partner index never needs to
    retreat as scores at the right endpoint increase. Indices here start at 0.
    """
    m = len(row)
    b, k = 2 * n - m, m - n
    first_failure = b + 1
    answer = factorial(n)
    for j in range(k):
        right = m - 1 - j
        left = max(b + 1, b + j)
        while first_failure < right and row[first_failure] + row[right] >= row[0]:
            first_failure += 1
        degree = int(j == 0) + max(0, min(first_failure, right) - left)
        if degree == 0:
            return 0
        answer *= degree
    return answer


def all_pairings(n, row):
    """Subset recursion choosing a middle vertex, independent of degree rule."""
    m = len(row)
    b = 2 * n - m
    @lru_cache(None)
    def visit(group):
        if not group:
            return 1
        anchor = group[len(group) // 2]
        ans = 0
        for t in group:
            if t == anchor:
                continue
            if anchor == b or t == b or row[t] + row[anchor] >= row[0]:
                ans += visit(tuple(i for i in group if i != t and i != anchor))
        return ans
    result = factorial(n) * visit(tuple(range(b, m)))
    visit.cache_clear()
    return result


def check_counts():
    rng = Random(79717)
    general = fractional = paired = 0
    for n in range(2, 13):
        for m in range(n + 1, 2 * n + 1):
            s, k = 2 * n - m, m - n
            shifts = {Fraction(1, 7), Fraction(7, 4), Fraction(1), Fraction(9, 4),
                      Fraction(2 * m + 1, 2), Fraction(s), Fraction(s) - Fraction(1, 1000),
                      Fraction(s) + Fraction(1, 1000), Fraction(s + 1) - Fraction(1, 1000)}
            rows = []
            for c in sorted(x for x in shifts if x > 0):
                row = tuple(m - t + c for t in range(1, m + 1))
                expected = (factorial(n) if k == 1 else
                            0 if c < s else
                            factorial(n) * prod(min(2 * t - 1, 1 + floor(c) - s)
                                                for t in range(1, k + 1)))
                require(count_one_pass(n, row) == expected, n, m, c, expected)
                fractional += int(c.denominator > 1)
                rows.append(row)
            for _ in range(16):
                row = tuple(sorted(rng.sample(range(1, 500), m), reverse=True))
                if m == n + 1 or row[1] + row[2] > row[0]:
                    rows.append(row)
            for row in rows:
                one = count_one_pass(n, row)
                require(one == count_words(n, row), n, row, one)
                require(bool(one) == (find_word(n, row) is not None), n, row, one)
                if n <= 7:
                    require(one == all_pairings(n, row), n, row, one)
                    paired += 1
                general += 1
    print('One-pass product / manuscript count / existence tests:', general)
    print('Of which explicit pairing recurrence:', paired)
    print('Of which noninteger additive shifts checked with floor(c):', fractional)


def common_profile_ok(word, rows):
    """A failed common profile is an immediate failure of universality."""
    bundles = [[] for _ in rows]
    for rank, agent in enumerate(word):
        bundles[agent - 1].append(rank)
    for i, row in enumerate(rows):
        own = sum(row[r] for r in bundles[i])
        for j, bundle in enumerate(bundles):
            if j != i and own < sum(row[r] for r in bundle[:-1]):
                return False
    return True


def numeric_words(x, y, z):
    """The source side directly enumerates agents in order of decreasing x or y."""
    r = len(x)
    ordered_x = sorted(x, reverse=True)
    ordered_y = sorted(y, reverse=True)
    words = set()
    for early, late in product(permutations(range(1, r + 1)), repeat=2):
        sums = [0] * r
        for a, v in zip(early, ordered_x):
            sums[a - 1] += v
        for a, v in zip(late, ordered_y):
            sums[a - 1] += v
        if tuple(sums) == z:
            words.add((r + 1,) + early + late + (r + 1,))
    return words


def check_reduction():
    cases = [
        ((1, 3), (1, 3), (2, 6)),
        ((1, 3), (1, 3), (3, 5)),
        ((1, 1), (1, 1), (2, 2)),
        ((3, 1), (2, 1), (4, 3)),
        ((4, 1, 2), (1, 3, 2), (4, 6, 3)),
        ((2, 1, 2), (3, 1, 1), (3, 4, 3)),
        ((3, 2, 1), (2, 3, 1), (5, 5, 2)),
        ((1, 1, 1), (1, 1, 1), (2, 2, 2)),
        ((1, 1, 1), (1, 1, 3), (3, 2, 3)),
    ]
    total = 0
    for x, y, z in cases:
        n = len(x) + 1
        expected = numeric_words(x, y, z)
        rows, _, _ = reduction(x, y, z)
        require(len({row[1:] for row in rows}) == 1)
        require(max(row[0] for row in rows) <= 40 * len(x) * (1 + max(x + y + z)))
        # All words, including omitted and repeated labels. No position test.
        actual = {w for w in product(range(1, n + 1), repeat=2 * n)
                  if common_profile_ok(w, rows) and universal_by_play(w, rows)}
        require(actual == expected, x, y, z, actual, expected)
        total += n ** (2 * n)
        print('Direct-play reduction sample', x, y, z, 'matching words', len(actual))
    print('Complete labelled words across reduction samples:', total)


if __name__ == '__main__':
    print('Python', sys.version.split()[0])
    check_defects()
    check_examples()
    check_counts()
    check_reduction()
    print('All independent comparisons passed.')
