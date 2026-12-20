"""Direct finite checks for two-row peak queries. Run with Python 3.10+.

The cost oracle knows only a list of feasible rows and a Boolean truth table.
It uses neither transfers nor an analytical lower bound. Bit i names row i.
"""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement, product


def require(condition, *context):
    if not condition:
        raise AssertionError(context)


def capacities(m, total_limit):
    """One ordering per multiset of m positive capacities."""
    for increasing in combinations_with_replacement(range(1, total_limit - m + 2), m):
        if sum(increasing) <= total_limit:
            yield increasing[::-1]


def buckets(c):
    """Enumerate the full box and group by the first-row total."""
    result = defaultdict(list)
    for x in product(*(range(a + 1) for a in c)):
        result[sum(x)].append(x)
    return result


def peaks(c, rows, hx, hy=None):
    if hy is None:
        hy = hx
    return [(sum(sorted(x)[-hx:]),
             sum(sorted(a - b for a, b in zip(c, x))[-hy:])) for x in rows]


def outcomes(scores, u, v):
    return sum(1 << i for i, (s, t) in enumerate(scores) if s > u and t > v)


def representatives(values):
    # One integer cap for each realizable vector of strict comparisons.
    return [min(values) - 1, *sorted(set(values))]


class Oracle:
    def __init__(self, rows):
        self.rows = rows
        self.m = len(rows[0])
        self.all = (1 << len(rows)) - 1
        self.by_column = [defaultdict(int) for _ in range(self.m)]
        for i, row in enumerate(rows):
            for j, value in enumerate(row):
                self.by_column[j][value] |= 1 << i

    def fixed_and_certificates(self, yes):
        """Return F, shortest sorted prefix P, and masks of rows at each C."""
        no = self.all ^ yes
        small, large = sorted((yes, no), key=int.bit_count)
        matches = []
        while small:
            bit = small & -small
            row = self.rows[bit.bit_length() - 1]
            matches.append((bit, [col[val] for col, val in zip(self.by_column, row)]))
            small ^= bit

        def ambiguous(columns):
            # Find both endpoints of every opposite pair agreeing on columns.
            mixed = 0
            for bit, same_value in matches:
                others = large
                for j in columns:
                    others &= same_value[j]
                    if not others:
                        break
                if others:
                    mixed |= bit | others
            return mixed

        prefix = next(k for k in range(self.m + 1) if not ambiguous(range(k)))
        outstanding = self.all
        cert = []
        for k in range(self.m + 1):
            previous = outstanding
            for columns in combinations(range(self.m), k):
                mixed = ambiguous(columns)
                outstanding &= mixed
                if not mixed:
                    cert.append(previous)
                    return k, prefix, tuple(cert)
            cert.append(previous ^ outstanding)
        raise AssertionError("Even the full row was ambiguous")

    def depth(self, yes):
        """Minimize the worst remaining depth over informative questions."""
        no = self.all ^ yes
        questions = [tuple(col.values()) for col in self.by_column]

        @cache
        def solve(state):
            if not state & yes or not state & no:
                return 0
            best = self.m + 1
            for question in questions:
                worst = 0
                for answer in question:
                    child = state & answer
                    if child == state:  # A constant question gives no information.
                        break
                    if child:
                        worst = max(worst, 1 + solve(child))
                        if worst >= best:
                            break
                else:
                    best = worst
                    if best == 1:
                        break
            return best

        result = solve(self.all)
        solve.cache_clear()
        return result


def nonneighbors(c, rows, yes):
    """Independent graph calculation using feasible unit transfers."""
    same = [set(range(len(c))) for _ in c]
    lookup = {x: i for i, x in enumerate(rows)}
    if 2 * yes.bit_count() > len(rows):
        yes ^= (1 << len(rows)) - 1
    for i, x in enumerate(rows):
        if not (yes >> i) & 1:
            continue
        for j, amount in enumerate(x):
            if amount:
                for k, cap in enumerate(c):
                    if j == k or x[k] == cap or k not in same[j]:
                        continue
                    other = list(x)
                    other[j] -= 1
                    other[k] += 1
                    if not (yes >> lookup[tuple(other)]) & 1:
                        same[j].remove(k)
                        same[k].remove(j)
    return same


def check_graph(c, rows, yes, fixed):
    same = nonneighbors(c, rows, yes)
    require(all(same[j] == group for group in same for j in group), c, rows, yes)
    require(fixed == len(c) - max(map(len, same)), c, rows, yes, fixed, same)


def evaluate(c, oracle, yes):
    fixed, prefix, cert = oracle.fixed_and_certificates(yes)
    depth = oracle.depth(yes)
    worst_cert = max(i for i, group in enumerate(cert) if group)
    require(sum(cert) == oracle.all, c, yes, cert)
    require(worst_cert <= depth <= fixed <= prefix <= len(c) - 1, c, yes)
    check_graph(c, oracle.rows, yes, fixed)
    return fixed, prefix, depth, cert


def graph_tests():
    count = 0
    for m in range(2, 6):
        for c in capacities(m, 5):
            for rows in buckets(c).values():
                oracle = Oracle(rows)
                for yes in range(oracle.all + 1):
                    fixed, _, _ = oracle.fixed_and_certificates(yes)
                    check_graph(c, rows, yes, fixed)
                    count += 1
    print(f"Arbitrary Boolean labelings checked for fixed lists: {count}")


def zero_tests():
    # A zero-capacity column can destroy transitivity if retained.
    c = (2, 1, 1, 0)
    rows = buckets(c)[3]
    yes = outcomes(peaks(c, rows, 2), 2, 0)
    same = nonneighbors(c, rows, yes)
    require(3 in same[0] and 1 in same[3] and 1 not in same[0], same)
    untrimmed = Oracle(rows)
    trimmed = Oracle([x[:-1] for x in rows])
    require(untrimmed.fixed_and_certificates(yes) == trimmed.fixed_and_certificates(yes))
    require(untrimmed.depth(yes) == trimmed.depth(yes) == 1)
    check_graph(c[:-1], trimmed.rows, yes, 1)
    # Fewer nonzero columns than h makes each peak its public row sum.
    c = (2, 0, 3, 0)
    for total, rows in buckets(c).items():
        require(set(peaks(c, rows, 3)) == {(total, sum(c) - total)}, c, rows)
    print("Zero-column checks passed, including the transitivity counterexample")


def boundary_tests():
    # h = 1 is outside the theorem. Its right side 2h-2 would be zero.
    c = (3, 2, 2, 1)
    rows = buckets(c)[3]
    yes = outcomes(peaks(c, rows, 1), 1, 2)
    fixed, prefix, depth, _ = evaluate(c, Oracle(rows), yes)
    require((fixed, prefix, depth) == (3, 3, 2), c, yes)
    for k, (a, b, third, _) in enumerate(rows):
        # Ask b first. The next question depends on its value.
        answer = third == 2 if b == 1 else a == 0
        require(answer == bool((yes >> k) & 1), rows[k], answer)
    # The shortest sorted prefix need not be an optimal fixed list.
    c = (3, 2, 2, 2, 2, 1)
    rows = buckets(c)[4]
    yes = outcomes(peaks(c, rows, 2), 3, 4)
    fixed, prefix, depth, _ = evaluate(c, Oracle(rows), yes)
    require((fixed, prefix, depth) == (4, 5, 4), c, yes)
    print("Boundary cases passed: F-D=1 at h=1 and F=4<P=5 at h=2")


def grid(limit=12, max_m=8, unequal=False):
    counts = Counter()
    gaps = Counter()
    min_m = 4 if unequal else 3
    for m in range(min_m, max_m + 1):
        for c in capacities(m, limit):
            counts["capacities"] += 1
            for total, rows in buckets(c).items():
                if total == 0 or total == sum(c):
                    continue
                counts["margins"] += 1
                counts["tables"] += len(rows)
                oracle = Oracle(rows)
                memo = {}
                for hx, hy in product(range(2, m), repeat=2):
                    if (hx != hy) != unequal:
                        continue
                    scores = peaks(c, rows, hx, hy)
                    us, vs = map(representatives, zip(*scores))
                    for u, v in product(us, vs):
                        yes = outcomes(scores, u, v)
                        if yes not in memo:
                            memo[yes] = evaluate(c, oracle, yes)
                            counts["truth tables"] += 1
                        fixed, prefix, depth, _ = memo[yes]
                        info = (c, total, hx, hy, u, v, fixed, prefix, depth)
                        require(prefix - depth <= max(hx, hy), info)
                        if hx == hy:
                            require(fixed - depth <= 2 * hx - 2, info)
                            if prefix >= 2 * hx + 1 and depth >= 2:
                                require(depth >= prefix - 2 * hx + 2, info)
                                counts["long prefix"] += 1
                        counts["cap pairs"] += 1
                        counts["F < P"] += fixed < prefix
                        gaps[fixed - depth] += 1
    label = "Unequal ranks" if unequal else "Equal ranks"
    print(f"{label}, {min_m}..{max_m} columns and total <= {limit}: {dict(counts)}")
    print(f"F - D frequencies among cap pairs: {dict(sorted(gaps.items()))}")


def family():
    for q in range(2, 6):
        c = (4, 3, 3) + (2,) * q + (1, 1)
        rows = buckets(c)[6]
        yes = outcomes(peaks(c, rows, 2), 5, 5)
        fixed, prefix, depth, cert = evaluate(c, Oracle(rows), yes)
        expected = {(0, 3, 3) + (0,) * (q + 2)}
        for j in range(q):
            expected.add((4, 0, 0) + (0,) * j + (2,) + (0,) * (q + 1 - j))
        actual = {r for i, r in enumerate(rows) if yes & (1 << i)}
        require(actual == expected, q, actual)
        require((fixed, depth) == (q + 3, q + 1), q, fixed, depth)
        require(yes & cert[2] == yes and not any(cert[3:]), q, cert)
        baseline_x = (3, 2, 1) + (0,) * (q + 2)
        baseline_y = (3, 2, 1) + (2,) * q + (0, 0)
        aggregate = tuple(a + b for a, b in zip(baseline_x, baseline_y))
        require((sum(baseline_x), sum(baseline_y)) == (6, sum(c) - 6), q)
        require(peaks(aggregate, [baseline_x], 2) == [(5, 5)], q)
        require((sum(sorted(aggregate)[-2:]), sum(sorted(c)[-2:])) == (10, 7), q)
        print(f"q={q}: tables={len(rows)}, passing={len(actual)}, F={fixed}, "
              f"P={prefix}, D={depth}, counts at C=0,1,2={tuple(b.bit_count() for b in cert[:3])}")


def rank_three():
    c = (6, 4, 4, 4, 3, 3, 3, 1, 1, 1)
    rows = [x for x in product(*(range(cap + 1) for cap in c)) if sum(x) == 12]
    yes = outcomes(peaks(c, rows, 3), 11, 11)
    fixed, prefix, depth, cert = evaluate(c, Oracle(rows), yes)
    require((fixed, prefix, depth) == (7, 7, 4), c)
    require(yes.bit_count() == 4 and yes == cert[3], c)
    require(cert[1].bit_count() == len(rows) - 4, c)
    print(f"h=q=3: tables={len(rows)}, passing={yes.bit_count()}, "
          f"F={fixed}, P={prefix}, D={depth}, max C=3")


def mixed_family():
    for q in (3, 4):
        c = (4, 3, 3, 3) + (2,) * q + (1, 1, 1)
        rows = [x for x in product(*(range(cap + 1) for cap in c)) if sum(x) == 6]
        yes = outcomes(peaks(c, rows, 2, 3), 5, 8)
        fixed, prefix, depth, cert = evaluate(c, Oracle(rows), yes)
        require((fixed, prefix, depth) == (q + 4, q + 4, q + 1), c)
        require(yes.bit_count() == q + 3, c)
        print(f"hx=2, hy=3, q={q}: tables={len(rows)}, passing={yes.bit_count()}, "
              f"F={fixed}, P={prefix}, D={depth}, max C={max(k for k, b in enumerate(cert) if b)}")


if __name__ == "__main__":
    zero_tests()
    boundary_tests()
    graph_tests()
    grid()
    family()
    rank_three()
    grid(unequal=True)
    mixed_family()
