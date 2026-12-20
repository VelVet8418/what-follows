"""Universal EFX for sincere drafts. Python 3.10+, standard library only.

Labels, objects and turn numbers are one-based. A score row lists values from
best to worst. Use integers or fractions.Fraction for exact arithmetic.
Public functions
    classify(word, rows)    -> None if universal, else a replayable Witness
    worst_arc(word,i,j,row) -> worst EFX defect and a realizing ranking
    count_words(n,row)      -> count of universal labelled words for a common row
    find_word(n,row)        -> one universal word if one exists, else None
See proof.md for the range of each result, and test_rank_drafts.py for checks.
"""
from dataclasses import asdict, dataclass
from fractions import Fraction
from math import factorial
import argparse
import json


def strict(row):
    if not row or any(type(x) not in (int, Fraction) for x in row):
        raise ValueError("Use a nonempty row of integers or Fractions")
    if row[-1] <= 0 or any(a <= b for a, b in zip(row, row[1:])):
        raise ValueError("Scores must be strictly decreasing and positive")


def short_draft(n, row, *, common=True):
    strict(row)
    if not (2 <= n < len(row) <= 2*n):
        raise ValueError("The position theorem requires n >= 2 and n < m <= 2n")
    if common and len(row) >= n+2 and row[1] + row[2] <= row[0]:
        raise ValueError("For m >= n+2 the position theorem requires a_2 + a_3 > a_1")


def positions(word, n):
    groups = {i: [] for i in range(1, n+1)}
    for turn, label in enumerate(word, 1):
        if type(label) != int or label not in groups:
            raise ValueError(f"Every label must be an integer from 1 to {n}")
        groups[label].append(turn)
    return groups


@dataclass(frozen=True)
class Witness:
    reason: str
    observer: int
    target: int
    observer_ranking: tuple
    removed_good: int
    own_value: object
    other_after_removal: object


def replay(word, observer, target, row, ranking):
    """Direct sincere play. The other agents prefer the smaller object number."""
    goods = list(range(1, len(word)+1))
    if sorted(ranking) != goods or len(row) != len(word) or observer == target:
        raise ValueError("Invalid ranking, row length, or agent pair")
    value = dict(zip(ranking, row))
    remaining = set(goods)
    observed = []
    for i in word:
        chosen = max(remaining, key=value.get) if i == observer else min(remaining)
        observed.append(chosen)
        remaining.remove(chosen)
    if observed != goods:
        raise ValueError("This ranking does not induce the promised time labels")
    own = sum(value[g] for i, g in zip(word, observed) if i == observer)
    other = [g for i, g in zip(word, observed) if i == target]
    removed = min(other, key=value.get, default=None)
    kept = sum(value[g] for g in other if g != removed)
    return own, kept, removed


def classify(word, rows):
    """Universal for the complete graph iff the return value is None."""
    n, m = len(rows), len(word)
    if n < 2:
        raise ValueError("Supply a score row for each of at least two agents")
    for row in rows:
        if len(row) != m:
            raise ValueError("Score row length differs from word length")
        short_draft(n, row, common=False)
    exceptions = {i for i,row in enumerate(rows, 1) if row[1] + row[2] <= row[0]}
    if m >= n+2 and len(exceptions) > 2*n-m:
        raise ValueError("When m >= n+2, at most 2n-m rows may fail a_2 + a_3 > a_1")
    pos = positions(word, n)

    def failure(reason, i, j, front=()):
        rank = tuple(front) + tuple(t for t in range(1, m+1) if t not in front)
        own, kept, removed = replay(word, i, j, rows[i-1], rank)
        if not own < kept:
            raise ArithmeticError("Failed to replay a strict EFX violation")
        return Witness(reason, i, j, rank, removed, own, kept)

    missing = [i for i in pos if not pos[i]]
    one = [i for i in pos if len(pos[i]) == 1]
    many = [i for i in pos if len(pos[i]) >= 2]
    if missing:
        return failure("absent agent", missing[0], many[0])
    big = [i for i in many if len(pos[i]) >= 3]
    if big:
        i, j = next(i for i in one if i not in exceptions), big[0]
        return failure("one versus three or more", i, j,
                       [pos[i][0], pos[j][0], pos[j][1]])
    first = min(many, key=lambda i: pos[i][0])
    b = pos[first][0]
    for i in one:
        if pos[i][0] > b:
            return failure("late singleton", i, first)
    for i in many:
        p, q = pos[i]
        a = rows[i-1]
        if i != first and a[p-1] + a[q-1] < a[0]:
            return failure("insufficient pair", i, first, [b])
    return None


def count_words(n, row):
    """Count universal words for a common scoring row by nested neighborhoods."""
    short_draft(n, row)
    m = len(row)
    b = 2*n - m + 1
    count = 0
    for q in range(b+1, m+1):
        remaining = [t for t in range(b+1, m+1) if t != q]
        ways = 1
        while remaining:
            last = remaining.pop()
            degree = sum(row[t-1] + row[last-1] >= row[0] for t in remaining)
            if not degree:
                ways = 0
                break
            ways *= degree
            remaining.pop(0)  # Any neighbor is equivalent at this step.
        count += ways
    return factorial(n)*count


def find_word(n, row):
    """Construct a universal labelled word for a common row, or return None."""
    short_draft(n, row)
    m = len(row)
    b = 2*n - m + 1
    word = tuple(range(1, n+1)) + tuple(range(n, b-1, -1))
    for i in range(b+1, n+1):
        # The two turns are i and b+m-i.
        if row[i-1] + row[b+m-i-1] < row[0]:
            return None
    return word


def worst_arc(word, i, j, row, h=1):
    """Worst signed EFhX defect and a realizing observer ranking, O(m^2).

    This part requires only strictly decreasing positive rank scores, for any
    word length m >= 1. The chosen h least valuable goods are removed from j.
    The result for an empty target is minus the observer's minimum own value.
    """
    strict(row)
    if len(row) != len(word) or i == j or type(h) != int or h < 0:
        raise ValueError("Invalid row length, agent pair or removal budget")
    m = len(word)
    targets = [t for t, a in enumerate(word, 1) if a == j]
    active = set(targets[:max(0, len(targets)-h)])
    main = [t for t, a in enumerate(word, 1) if a == i or t in active]
    neutral = [t for t, a in enumerate(word, 1) if a != i and t not in active]
    r, s = len(main), len(neutral)
    # next_own[u] is the earliest unplaced i-pick after u main goods.
    next_own = [m+1]*(r+1)
    for u in range(r-1, -1, -1):
        next_own[u] = main[u] if word[main[u]-1] == i else next_own[u+1]
    dp = [[None]*(s+1) for _ in range(r+1)]
    parent = {}
    dp[0][0] = 0

    def update(x, y, value, step):
        if dp[x][y] is None or value > dp[x][y]:
            dp[x][y] = value
            parent[x, y] = step

    for u in range(r+1):
        for v in range(s+1):
            score = dp[u][v]
            if score is None:
                continue
            if u < r:
                sign = 1 if main[u] in active else -1
                update(u+1, v, score + sign*row[u+v], "main")
            if v < s and neutral[v] < next_own[u]:
                update(u, v+1, score, "neutral")
    u, v = r, s
    rev = []
    while u + v:
        if parent[u, v] == "main":
            u -= 1
            rev.append(main[u])
        else:
            v -= 1
            rev.append(neutral[v])
    return dp[r][s], tuple(reversed(rev))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("word", help="Agent labels separated by commas, e.g. 1,2,3,2,3")
    parser.add_argument("--scores", help="Common descending scores separated by commas. "
                        "Separate multiple rows by / for different agents. Default: m,...,1.")
    opts = parser.parse_args()
    word = tuple(map(int, opts.word.split(",")))
    if opts.scores:
        rows = [tuple(map(Fraction, line.split(","))) for line in opts.scores.split("/")]
    else:
        rows = [tuple(range(len(word), 0, -1))]
    if len(rows) == 1:
        rows *= opts.n
    if len(rows) != opts.n:
        parser.error("Supply a common row or one row for each agent")
    violation = classify(word, rows)
    report = {"universal": violation is None,
              "violation": asdict(violation) if violation else None}
    if len(set(rows)) == 1:
        report["number_of_universal_words"] = count_words(opts.n, rows[0])
        report["example_universal_word"] = find_word(opts.n, rows[0])
    print(json.dumps(report, indent=2, default=str))


if __name__ == "__main__":
    main()
