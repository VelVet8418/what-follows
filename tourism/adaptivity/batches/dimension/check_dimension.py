"""Small exact checks for DIMENSION.md. Python 3.10+, standard library only."""

from functools import cache
from itertools import combinations, combinations_with_replacement, product


class Slice:
    def __init__(self, capacities, total):
        self.c = capacities
        self.m = len(self.c)
        self.rows = [row for row in product(*(range(b + 1) for b in self.c))
                     if sum(row) == total]
        self.all = (1 << len(self.rows)) - 1
        self.answers = [[0] * (b + 1) for b in self.c]
        for index, row in enumerate(self.rows):
            for col, value in enumerate(row):
                self.answers[col][value] |= 1 << index
        self.peaks = {}

    def thresholds(self, rank, second=False):
        """Return threshold masks indexed by all observed peak sums."""
        key = rank, second
        if key not in self.peaks:
            by_sum = {}
            for index, row in enumerate(self.rows):
                values = (tuple(b - x for b, x in zip(self.c, row))
                          if second else row)
                peak = sum(sorted(values, reverse=True)[:rank])
                by_sum[peak] = by_sum.get(peak, 0) | (1 << index)
            mask = 0
            for peak in sorted(by_sum, reverse=True):
                mask |= by_sum[peak]
                by_sum[peak] = mask
            self.peaks[key] = by_sum
        return self.peaks[key]

    def costs(self, yes):
        """Compute D by minimax and F,P by direct projection conflicts."""
        no = self.all ^ yes
        if not yes or not no:
            return 0, 0, 0

        @cache
        def depth(states):
            if not states & yes or not states & no:
                return 0
            best = self.m
            for answers in self.answers:
                worst = 0
                for group in answers:
                    branch = states & group
                    if branch == states:  # A repeated or otherwise fixed query.
                        break
                    if branch:
                        worst = max(worst, 1 + depth(branch))
                        if worst >= best:
                            break
                else:
                    best = worst
                if best == 1:
                    break
            return best

        adaptive = depth(self.all)
        depth.cache_clear()
        small, large = ((yes, no) if yes.bit_count() <= no.bit_count()
                        else (no, yes))

        def sufficient(columns):
            # A row of the minority class must have no opposite completion.
            remaining = small
            while remaining:
                bit = remaining & -remaining
                row = self.rows[bit.bit_length() - 1]
                opposite = large
                for col in columns:
                    opposite &= self.answers[col][row[col]]
                if opposite:
                    return False
                remaining ^= bit
            return True

        indices = tuple(range(self.m))
        prefix = next(k for k in range(self.m) if sufficient(indices[:k]))
        fixed = next(k for k in range(prefix + 1)
                     if any(sufficient(cols) for cols in combinations(indices, k)))
        return adaptive, fixed, prefix


def example(c, total, a, p, first_threshold, second_threshold, expected):
    domain = Slice(c, total)
    yes = (domain.thresholds(a)[first_threshold]
           & domain.thresholds(p, True)[second_threshold])
    costs = domain.costs(yes)
    assert costs == expected, (c, total, a, p, expected, costs)
    print(f"m={len(c)}, ranks={a},{p}, D,F,P={costs}")


def bounded_check(max_capacity=3, max_size=6):
    checked = 0
    for m in range(3, max_size + 1):
        for ascending in combinations_with_replacement(range(1, max_capacity + 1), m):
            c = ascending[::-1]
            for total in range(1, sum(c)):
                domain = Slice(c, total)
                costs = {}
                for a, p in combinations_with_replacement(range(2, m), 2):
                    if m > a + p:
                        continue
                    first = domain.thresholds(a)
                    second = domain.thresholds(p, True)
                    for u, v in product(first, second):
                        yes = first[u] & second[v]
                        if not yes or yes == domain.all:
                            continue
                        if yes not in costs:
                            costs[yes] = domain.costs(yes)
                        d, f, prefix = costs[yes]
                        assert d <= f <= prefix <= d + p, (c, total, a, p, u, v)
                        assert f < d + p, (c, total, a, p, u, v, d, f)
                        checked += 1
    print(f"Checked {checked} nonconstant threshold pairs "
          f"with m <= min(a+p,{max_size}) and capacities <= {max_capacity}.")


if __name__ == "__main__":
    for a, p in [(2, 2), (2, 3), (3, 3), (3, 4)]:
        example((5,) * p + (2,) * (a - 1) + (1,), 2 * a - 1, a, p,
                2 * a - 1, 5 * p - 1, (a - 1, a - 1, a + p - 1))
    example((9, 5, 4, 2, 1), 10, 2, 2, 10, 8, (2, 4, 4))
    example((11, 6, 5, 4, 2, 1), 12, 2, 3, 12, 14, (2, 5, 5))
    example((11, 11, 6, 5, 4, 2, 1), 23, 3, 3, 23, 14, (3, 6, 6))
    bounded_check()
