"""Two-row peak decisions. Python 3.10+, standard library, offline.

Public Python indices are zero-based. The command line reports one-based months.
The fixed-list solver uses integers of the same scale as the input. Exact tree
search branches on individual replies and is intended for small instances.
"""

from __future__ import annotations

import argparse
import json
from dataclasses import dataclass
from functools import cache
from itertools import combinations
from pathlib import Path


@dataclass(frozen=True)
class Problem:
    c: tuple[int, ...]
    R: int
    u: int
    v: int
    h: int = 2
    h_y: int | None = None

    def __post_init__(self):
        if self.h_y is None:
            object.__setattr__(self, "h_y", self.h)
        if any(type(a) is not int for a in (*self.c, self.R, self.u, self.v, self.h, self.h_y)):
            raise ValueError("Expected integer totals, caps and rank")
        if not all(2 <= h < len(self.c) for h in (self.h, self.h_y)):
            raise ValueError("Require each rank between 2 and the number of columns minus one")
        if min(self.c) < 1 or not 0 < self.R < sum(self.c):
            raise ValueError("Require positive column and row totals")

    def check_row(self, x):
        if (len(x) != len(self.c) or
                any(type(a) is not int or not 0 <= a <= c for a, c in zip(x, self.c))
                or sum(x) != self.R):
            raise ValueError("Row violates the margins or integrality")

    def decision(self, x):
        self.check_row(x)
        y = tuple(c - a for c, a in zip(self.c, x))
        return peak(x, self.h) > self.u and peak(y, self.h_y) > self.v


def peak(row, h):
    return sum(sorted(row, reverse=True)[:h])


def _transfer(c, R, u, v, h, h_y, i, j, known):
    """Find z failing in this row, w=z+e_i-e_j passing in both, if possible."""
    d = R - u
    if d < 1 or u < h or c[i] < 2:
        return None
    rest = tuple(k for k in range(len(c)) if k not in (i, j))
    for companions in combinations(rest, h - 1):
        X = (i, *companions)
        inside = tuple(k for k in X if k not in known)
        outside = tuple(k for k in range(len(c)) if k not in X and k not in known)
        inner_mass = u - sum(a for k, a in known.items() if k in X)
        outer_mass = d - sum(a for k, a in known.items() if k not in X)
        upper = {k: c[k] - (k == i) for k in inside}
        if sum(upper.values()) < inner_mass or outer_mass < 1:
            continue
        floor = max([1] + [a for k, a in known.items() if k not in X])
        limit = min([inner_mass // len(inside), *upper.values()] +
                    [a for k, a in known.items() if k in X])
        if floor > limit:
            continue
        for Y in combinations(range(len(c)), h_y):
            bound = sum(c[k] for k in Y) - v - 1 - (i in Y) + (j in Y)
            bound -= sum(a for k, a in known.items() if k in Y)
            if bound < 0:
                continue
            overlap = sum(k in Y for k in inside)
            need = inner_mass - sum(upper[k] for k in inside if k not in Y)

            def slack(s):
                total = sum(min(c[k], s) for k in outside)
                away = sum(min(c[k], s) for k in outside if k not in Y)
                minimum_inside = max(s * overlap, need)
                minimum_outside = max(int(j in Y), outer_mass - away)
                return min(total - outer_mass, bound - minimum_inside - minimum_outside)

            # The forward differences of this concave integer function decrease.
            lo, hi = floor, limit
            while lo < hi:
                mid = (lo + hi) // 2
                if slack(mid) < slack(mid + 1):
                    lo = mid + 1
                else:
                    hi = mid
            if slack(lo) < 0:
                continue

            # Start at the lower bounds, then prefer columns outside Y.
            s = lo
            z = [known.get(k, s if k in X else int(k == j)) for k in range(len(c))]
            for group, total in ((inside, inner_mass), (outside, outer_mass)):
                left = total - sum(z[k] for k in group)
                for k in sorted(group, key=lambda k: k in Y):
                    cap = upper[k] if k in X else min(c[k], s)
                    take = min(left, cap - z[k])
                    z[k] += take
                    left -= take
                if left:
                    raise ArithmeticError("Inconsistent transfer bounds")
            w = z.copy()
            w[i] += 1
            w[j] -= 1
            return tuple(z), tuple(w)
    return None


def separator(p, i, j, answers=None):
    """Opposite decisions joined by one unit transfer on i,j, or None."""
    answers = {} if answers is None else answers
    _residual(p, answers)
    if (i == j or i in answers or j in answers or
            not (0 <= i < len(p.c) and 0 <= j < len(p.c))):
        raise ValueError("Use two different hidden column indices")
    for reverse in (False, True):
        if reverse:
            R, u, v, h, h_y = sum(p.c) - p.R, p.v, p.u, p.h_y, p.h
            known = {k: p.c[k] - a for k, a in answers.items()}
        else:
            R, u, v, h, h_y = p.R, p.u, p.v, p.h, p.h_y
            known = answers
        for recipient, donor in ((i, j), (j, i)):
            pair = _transfer(p.c, R, u, v, h, h_y, recipient, donor, known)
            if pair is None:
                continue
            if reverse:
                pair = tuple(tuple(c - a for c, a in zip(p.c, row)) for row in pair)
            if p.decision(pair[0]) or not p.decision(pair[1]):
                raise ArithmeticError("The constructed transfer did not flip the label")
            return pair
    return None


def fixed(p, answers=None):
    """Return residual F, shortest decreasing-capacity prefix P, and hidden classes."""
    answers = {} if answers is None else answers
    _residual(p, answers)
    groups = []
    order = sorted((j for j in range(len(p.c)) if j not in answers), key=lambda j: -p.c[j])
    if not order:
        return 0, 0, ()
    for j in order:
        for group in groups:
            if separator(p, group[0], j, answers) is None:
                group.append(j)
                break
        else:
            groups.append([j])
    last = next(group for group in groups if order[-1] in group)
    prefix = max((k + 1 for k, j in enumerate(order) if j not in last), default=0)
    return len(order) - max(map(len, groups)), prefix, tuple(map(tuple, groups))


def _balanced(c, total):
    """Integer water filling for increasing capacities."""
    out = []
    for k, cap in enumerate(c):
        n = len(c) - k
        level, extra = divmod(total, n)
        if cap > level:
            out.extend([level + 1] * extra + [level] * (n - extra))
            break
        out.append(cap)
        total -= cap
    return tuple(out)


def _demands(c, r, top, cap):
    """Possible hidden witness subsets and how much they still need."""
    h = len(top)
    for k in range(min(h, len(c)) + 1):
        amount = max(0, cap + 1 - sum(top[:h - k]))
        if amount > r:
            continue
        for cols in combinations(range(len(c)), k):
            if sum(c[j] for j in cols) >= amount:
                yield frozenset(cols), amount


def _resolve(p, c, r, top_x, top_y):
    """True or False when forced, None when both decisions are possible."""
    other = sum(c) - r
    if (peak(top_x + _balanced(c, r), p.h) > p.u and
            peak(top_y + _balanced(c, other), p.h_y) > p.v):
        return True
    ys = tuple(_demands(c, other, top_y, p.v))
    for U, a in _demands(c, r, top_x, p.u):
        for V, b in ys:
            if a + b <= sum(c[j] for j in U | V):
                return None
    return False


def _top(values, h):
    return tuple(sorted(tuple(values) + (0,) * h, reverse=True)[:h])


def _residual(p, answers):
    if any(type(j) is not int or not 0 <= j < len(p.c) or
           type(x) is not int or not 0 <= x <= p.c[j] for j, x in answers.items()):
        raise ValueError("Invalid observation")
    c = tuple(sorted(a for j, a in enumerate(p.c) if j not in answers))
    r = p.R - sum(answers.values())
    if not 0 <= r <= sum(c):
        raise ValueError("Inconsistent observations")
    return c, r


def resolve(p, answers):
    """Map a dictionary of observed first-row counts to True, False or None."""
    c, r = _residual(p, answers)
    top_x = _top(answers.values(), p.h)
    top_y = _top((p.c[j] - x for j, x in answers.items()), p.h_y)
    return _resolve(p, c, r, top_x, top_y)


def certificates(p, x):
    """All shortest lists certifying the decision of the given table."""
    answer = p.decision(x)
    for k in range(len(p.c)):
        sets = tuple(cols for cols in combinations(range(len(p.c)), k)
                     if resolve(p, {j: x[j] for j in cols}) is answer)
        if sets:
            return sets
    raise ArithmeticError("The final column should be determined by totals")


def adaptive(p):
    """Return exact worst-case depth and all optimal first columns."""
    def cost(c, r, top_x, top_y, j, stop):
        rest = c[:j] + c[j + 1:]
        worst = 0
        for x in range(max(0, r - sum(rest)), min(r, c[j]) + 1):
            child = depth(rest, r - x, _top((*top_x, x), p.h),
                          _top((*top_y, c[j] - x), p.h_y))
            worst = max(worst, child + 1)
            if worst >= stop:
                break
        return worst

    @cache
    def depth(c, r, top_x, top_y):
        if _resolve(p, c, r, top_x, top_y) is not None:
            return 0
        best = len(c) - 1
        for j, cap in enumerate(c):
            if j and cap == c[j - 1]:
                continue
            best = min(best, cost(c, r, top_x, top_y, j, best))
            if best == 1:
                break
        return best

    c = tuple(sorted(p.c))
    root = c, p.R, (0,) * p.h, (0,) * p.h_y
    d = depth(*root)
    if not d:
        return 0, ()
    choices = {cap for j, cap in enumerate(c) if (not j or cap != c[j - 1]) and
               cost(*root, j, d + 1) == d}
    return d, tuple(j for j, cap in enumerate(p.c) if cap in choices)


def first_replies(p, first):
    """All feasible first-batch observations, on small instances."""
    if (len(set(first)) != len(first) or any(type(j) is not int or not 0 <= j < len(p.c)
                                           for j in first)):
        raise ValueError("Expected distinct column indices")

    def extend(k, r, total, answers):
        if k == len(first):
            yield answers
            return
        j = first[k]
        cap = p.c[j]
        for x in range(max(0, r - (total - cap)), min(r, cap) + 1):
            yield from extend(k + 1, r - x, total - cap, {**answers, j: x})

    yield from extend(0, p.R, sum(p.c), {})


def two_rounds(p):
    """Exact two-batch cost and one optimal first batch. Empty means a fixed list."""
    best, _, _ = fixed(p)
    choice = ()
    for size in range(1, max(1, best - 1)):
        if size + 1 >= best:
            break
        seen = set()
        for first in combinations(range(len(p.c)), size):
            signature = tuple(sorted(p.c[j] for j in first))
            if signature in seen:
                continue
            seen.add(signature)
            worst = size
            for answers in first_replies(p, first):
                worst = max(worst, size + fixed(p, answers)[0])
                if worst >= best:
                    break
            if worst < best:
                best, choice = worst, first
                if best == size + 1:
                    return best, choice
    return best, choice


def family(q=2, h=2):
    if type(q) is not int or type(h) is not int or q < h or h < 2:
        raise ValueError("Require integer q >= h >= 2")
    c = (2 * h,) + (h + 1,) * h + (h,) * q + (1,) * h
    R = h * (h + 1)
    return Problem(c, R, R - 1, R - 1, h)


def _one_based(sets):
    return [[j + 1 for j in cols] for cols in sets]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--input", type=Path, help="JSON with c, R, u, v and optional h, h_y, x")
    source.add_argument("--saarland", type=Path, help="Path to tourism/saarland.json")
    parser.add_argument("--depth", action="store_true",
                        help="Also enumerate possible adaptive answers on a SMALL input")
    parser.add_argument("--two-rounds", action="store_true",
                        help="Also enumerate the first batch on a SMALL input")
    args = parser.parse_args()
    if args.input:
        data = json.loads(args.input.read_text(encoding="utf-8-sig"))
        p = Problem(tuple(data["c"]), data["R"], data["u"], data["v"],
                    data.get("h", 2), data.get("h_y"))
        row = data.get("x")
    elif args.saarland:
        data = json.loads(args.saarland.read_text(encoding="utf-8-sig"))
        totals, row, second = data["published_2025"]
        if tuple(a + b for a, b in zip(row, second, strict=True)) != tuple(totals):
            raise ValueError("Inconsistent published rows")
        caps = tuple(sum(new) * peak(old, 2) // sum(old)
                     for old, new in zip(data["published_2024"][1:], (row, second), strict=True))
        p = Problem(tuple(totals), sum(row), *caps)
    else:
        p = family()
        row = (4, 0, 0, 2, 0, 0, 0)
    f, prefix, groups = fixed(p)
    report = {"F": f, "P": prefix, "classes": _one_based(groups)}
    if args.depth or not (args.input or args.saarland):
        d, first = adaptive(p)
        report.update(D=d, optimal_first_months=[j + 1 for j in first])
    if args.two_rounds:
        b, first = two_rounds(p)
        report.update(B2=b, one_optimal_first_batch=[j + 1 for j in first])
    if row is not None:
        sets = certificates(p, row)
        report.update(decision=p.decision(row), C=len(sets[0]),
                      shortest_certificates=_one_based(sets))
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
