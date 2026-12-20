"""Choose two query lists for rank two at every prefix length.

Place next to batch_plan.py. Use the same Python and CLI inputs. Python
indices are zero-based and CLI indices are one-based in original input order.
For P >= 5 the constructor returns the original plan. See ONE_REPLY.md.
"""

from __future__ import annotations

import argparse
import json
from dataclasses import dataclass
from itertools import combinations, permutations
from pathlib import Path

if __package__:
    from . import batch_plan as base
else:
    import batch_plan as base

Problem = base.Problem
Plan = base.Plan


def peak_point(f, lo, hi):
    """Return an integer maximizer of a concave function on [lo, hi]."""
    while lo < hi:
        mid = (lo + hi) // 2
        if f(mid) < f(mid + 1):
            lo = mid + 1
        else:
            hi = mid
    return lo


def projection(c, R, u, v, q, i, j, a, Y):
    """For one orientation, endpoint order, X={i,a}, Y, return the z interval."""
    X = (i, a)
    A, B = int(q in X), int(q in Y)
    I = tuple(k for k in X if k != q)
    N = tuple(k for k in range(len(c)) if k not in X and k != q)
    d = R - u
    M = sum(c[k] for k in Y) - v - 1 - (i in Y) + (j in Y)
    C = sum(c[k] - (k == i) for k in I)
    C0 = sum(c[k] - (k == i) for k in I if k not in Y)
    p, delta = sum(k in Y for k in I), int(j in Y)
    top = min(c[k] - (k == i) for k in I)
    if top < 1 or u < 2 or d < 1:
        return None

    def endpoints(s):
        lo, hi = (s, c[q]) if A else (0, min(c[q], s))
        H = sum(min(c[k], s) for k in N)
        Q = sum(min(c[k], s) for k in N if k not in Y)
        # Each pair encodes coefficient * z <= right side.
        bounds = [(A, u - len(I)*s), (-A, C-u),
                  (1-A, d-1), (A-1, H-d)]
        for f, g in ((p*s, 0), (u-C0, A)):
            for t, w in ((delta, 0), (d-Q, 1-A)):
                bounds.append((B-g-w, M-f-t))
        slack = []
        for coeff, rhs in bounds:
            if coeff == 0:
                slack.append(rhs)
            elif coeff == 1:
                hi = min(hi, rhs)
            else:
                assert coeff == -1
                lo = max(lo, -rhs)
        return lo, hi, min(hi-lo, *slack)

    def gap(s):
        return endpoints(s)[2]

    mid = peak_point(gap, 1, top)
    if gap(mid) < 0:
        return None
    # Find the first and last feasible integer s.
    lo, hi = 1, mid
    while lo < hi:
        k = (lo + hi) // 2
        if gap(k) >= 0:
            hi = k
        else:
            lo = k + 1
    start = lo
    lo, hi = mid, top
    while lo < hi:
        k = (lo + hi + 1) // 2
        if gap(k) >= 0:
            lo = k
        else:
            hi = k - 1
    stop = hi
    left = peak_point(lambda s: -endpoints(s)[0], start, stop)
    right = peak_point(lambda s: endpoints(s)[1], start, stop)
    return endpoints(left)[0], endpoints(right)[1]


def intervals(c, R, u, v, q):
    """Yield ((i,j), lo, hi) for each feasible witness, possibly with overlaps."""
    m = len(c)
    hidden = [k for k in range(m) if k != q]
    for rev, r, w, t in ((False, R, u, v), (True, sum(c)-R, v, u)):
        for i, j in permutations(hidden, 2):
            for a in range(m):
                if a in (i, j):
                    continue
                for Y in combinations(range(m), 2):
                    part = projection(c, r, w, t, q, i, j, a, Y)
                    if part is not None:
                        lo, hi = part
                        if rev:
                            lo, hi = c[q]-hi, c[q]-lo
                        yield tuple(sorted((i, j))), lo, hi


def pieces(c, R, u, v, q):
    """Partition feasible x_q by the exact residual graph."""
    low, high = max(0, R-sum(c)+c[q]), min(c[q], R)
    events = {low: [], high+1: []}
    for edge, lo, hi in intervals(c, R, u, v, q):
        events.setdefault(lo, []).append((edge, 1))
        events.setdefault(hi+1, []).append((edge, -1))
    active = {}
    points = sorted(events)
    for start, end in zip(points, points[1:]):
        for edge, change in events[start]:
            active[edge] = active.get(edge, 0) + change
            if not active[edge]:
                del active[edge]
        yield start, end-1, frozenset(active)


def depth_two_plan(c, R, u, v):
    """Optional diagnostic. The main constructor does not call this."""
    for q in range(len(c)):
        rules = []
        for lo, hi, edges in pieces(c, R, u, v, q):
            if not edges:
                rules.append((lo, hi, None))
                continue
            possible = set(next(iter(edges)))
            for edge in edges:
                possible.intersection_update(edge)
            if not possible:
                break
            rules.append((lo, hi, min(possible)))
        else:
            return q, rules
    return None


def _two_cover(edges):
    """Every cover must use at least one endpoint of the first edge."""
    if not edges:
        return True
    for b in next(iter(edges)):
        remaining = (e for e in edges if b not in e)
        first = next(remaining, None)
        if first is None:
            return True
        common = set(first)
        for edge in remaining:
            common.intersection_update(edge)
            if not common:
                break
        if common:
            return True
    return False


def _listed(c, groups):
    """Ask all hidden indices outside the last largest nonedge class."""
    if not groups:
        return ()
    saved = set(max(reversed(groups), key=len))
    ask = (j for g in groups for j in g if j not in saved)
    return tuple(sorted(ask, key=lambda j: (-c[j], j)))


@dataclass(frozen=True)
class ShortPlan(Plan):
    initial: tuple[int, ...]
    follow_up: bool

    @property
    def first_batch(self) -> tuple[int, ...]:
        return self.initial

    def second_batch(self, answers) -> tuple[int, ...]:
        base._expect(self.first_batch, answers, "first")
        base._complete(self.problem, answers)
        if not self.follow_up:
            return ()
        _, _, groups = base.fixed(self.problem, answers)
        final = _listed(self.problem.c, groups)
        if len(final) > 2:
            raise ArithmeticError("The chosen first query failed the coverage test")
        return final


def construct(problem: Problem) -> Plan:
    """Construct a plan of cost at most min(P,D+1) for all rank-two inputs."""
    if problem.h != 2 or problem.h_y != 2:
        raise ValueError("Both peak lengths must be 2")
    F, P, groups = base.fixed(problem)
    if P >= 5:
        return base.construct(problem)
    c = problem.c
    order = sorted(range(len(c)), key=lambda j: (-c[j], j))
    prefix = tuple(order[:P])
    if F <= 3:
        return ShortPlan(problem, prefix, None, _listed(c, groups), False)
    # The only remaining case is F=P=4. Certify a cost-three plan on
    # all feasible answers using finitely many interval endpoints.
    for q in order:
        if all(_two_cover(graph) for _, _, graph in
               pieces(c, problem.R, problem.u, problem.v, q)):
            return ShortPlan(problem, prefix, None, (q,), True)
    return ShortPlan(problem, prefix, None, prefix, False)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--input", type=Path, help="JSON object with c, R, u and v")
    source.add_argument("--saarland", type=Path, help="Public Saarland snapshot")
    parser.add_argument("--answers", type=Path, help="First-batch x replies")
    parser.add_argument("--second-answers", type=Path, help="Second-batch x replies")
    args = parser.parse_args(argv)
    if args.second_answers and not args.answers:
        parser.error("--second-answers requires --answers")
    try:
        if args.input:
            problem = base._problem(base._read(args.input))
        elif args.saarland:
            problem = base._saarland(base._read(args.saarland))
        else:
            problem = Problem((4, 3, 3, 2, 2, 1, 1), 6, 5, 5)
        plan = construct(problem)
        cfg = plan.configuration
        report = {
            "P": len(plan.prefix),
            "pivot": plan.prefix[-1]+1 if plan.prefix else None,
            "configuration": None if cfg is None else {
                "row": cfg.row, "a": cfg.a+1, "W": base._one_based(cfg.W),
                "t": cfg.t, "b": cfg.W[0]+1,
            },
            "first_batch": base._one_based(plan.first_batch),
        }
        if args.answers or not plan.first_batch:
            first = base._answers(args.answers, plan.first_batch) if args.answers else {}
            final = plan.second_batch(first)
            report["second_batch"] = base._one_based(final)
            if not final or args.second_answers:
                last = base._answers(args.second_answers, final) if args.second_answers else {}
                report["decision"] = plan.decision(first, last)
        print(json.dumps(report, indent=2))
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
