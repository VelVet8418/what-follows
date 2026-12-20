"""Construct two requests for two-month peaks when the shortest prefix P >= 5.

Python indices start at zero. JSON column numbers start at one, in input order.
The plan uses at most D+1 questions without computing D or enumerating replies.
See BATCH_PLAN.md for the argument and the scope of the guarantee.
"""
from __future__ import annotations

import argparse
import json
import sys
from collections.abc import Iterator, Mapping
from dataclasses import dataclass
from itertools import combinations
from pathlib import Path

if __package__ and "." in __package__:
    from ..frontier import Problem, fixed, peak, separator
else:
    # Also support direct execution from adaptivity/batches/.
    if not __package__:
        sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    from frontier import Problem, fixed, peak, separator


@dataclass(frozen=True)
class Configuration:
    """One feasible choice of the proof parameters. Its row reaches its cap + 1."""

    row: str
    a: int
    W: tuple[int, int]
    t: int


def _configurations(problem: Problem, prefix: tuple[int, ...]) -> Iterator[Configuration]:
    """Use the largest admissible t for each row, companion and witness pair."""
    c = problem.c
    E, pivot = prefix[:-1], prefix[-1]
    occupied = set(prefix)
    tail = [v for i, v in enumerate(c) if i not in occupied]
    g = len(prefix)-4
    for row, total, U, V in (("x", problem.R, problem.u+1, problem.v+1),
                             ("y", sum(c)-problem.R, problem.v+1, problem.u+1)):
        J = total-U
        if J < 0:
            continue
        for a in E:
            lo = max(1, U-1-c[a])
            t = min(c[pivot]-1, (U-1)//2)
            if t < lo:
                continue
            H = sum(min(v, t) for v in tail)
            for b, d in combinations((i for i in E if i != a), 2):
                K = c[b]+c[d]-V
                if K >= 0 and J <= g*t+H-1+min(K, 2*t):
                    yield Configuration(row, a, (b, d), t)


def _complete(problem: Problem, known: Mapping[int, int]) -> tuple[int, ...]:
    """Validate the box and residual total, then fill unobserved entries greedily."""
    c = problem.c
    if any(type(j) is not int or not 0 <= j < len(c) or
           type(a) is not int or not 0 <= a <= c[j] for j, a in known.items()):
        raise ValueError("Each answer must be an integer within its column bounds")
    remaining = problem.R-sum(known.values())
    if not 0 <= remaining <= sum(v for j, v in enumerate(c) if j not in known):
        raise ValueError("The answers are incompatible with the row total")
    x = []
    for j, v in enumerate(c):
        if j in known:
            x.append(known[j])
        else:
            take = min(v, remaining)
            x.append(take)
            remaining -= take
    return tuple(x)


def _expect(keys: tuple[int, ...], replies: Mapping[int, int], stage: str) -> None:
    if not isinstance(replies, Mapping) or set(replies) != set(keys):
        raise ValueError(f"Supply exactly the requested {stage} batch columns")


@dataclass(frozen=True)
class Plan:
    """Use construct(problem) to obtain a plan. Answers always give entries of x."""

    problem: Problem
    prefix: tuple[int, ...]
    configuration: Configuration | None

    @property
    def first_batch(self) -> tuple[int, ...]:
        if self.configuration is None:
            return self.prefix
        b = self.configuration.W[0]
        return tuple(i for i in self.prefix[:-1] if i != b)

    def second_batch(self, answers: Mapping[int, int]) -> tuple[int, ...]:
        """Choose the whole final list using just the first replies."""
        _expect(self.first_batch, answers, "first")
        _complete(self.problem, answers)
        if self.configuration is None:
            return ()
        b, pivot = self.configuration.W[0], self.prefix[-1]
        prefix = set(self.prefix)
        tail = [i for i in range(len(self.problem.c)) if i not in prefix]

        def touches_tail(i: int) -> bool:
            return any(separator(self.problem, i, j, answers) is not None for j in tail)

        # Prefix sufficiency excludes every transfer edge internal to the tail.
        # The only remaining possibilities are b to tail, pivot to tail and b-pivot.
        from_b = touches_tail(b)
        from_pivot = touches_tail(pivot)
        if from_b and from_pivot:
            return b, pivot
        if from_pivot:
            return (pivot,)
        if from_b or separator(self.problem, b, pivot, answers) is not None:
            return (b,)
        return ()

    def decision(self, answers: Mapping[int, int],
                 second_answers: Mapping[int, int] | None = None) -> bool:
        """Evaluate a completed transcript. No extra replies are accepted."""
        final = self.second_batch(answers)
        last = {} if second_answers is None else second_answers
        _expect(final, last, "second")
        return self.problem.decision(_complete(self.problem, {**answers, **last}))


def construct(problem: Problem) -> Plan:
    """Construct the plan in polynomial time for rank two and P >= 5."""
    if problem.h != 2 or problem.h_y != 2:
        raise ValueError("Both peak lengths must be 2")
    _, P, _ = fixed(problem)
    if P < 5:
        raise ValueError(f"This construction requires P >= 5. The instance has P={P}")
    order = sorted(range(len(problem.c)), key=lambda j: -problem.c[j])
    prefix = tuple(order[:P])
    return Plan(problem, prefix, next(_configurations(problem, prefix), None))


def _json_object(pairs):
    data = {}
    for key, value in pairs:
        if key in data:
            raise ValueError(f"Duplicate JSON key {key!r}")
        data[key] = value
    return data


def _read(path: Path) -> dict:
    data = json.loads(path.read_text(encoding="utf-8-sig"), object_pairs_hook=_json_object)
    if not isinstance(data, dict):
        raise ValueError(f"Expected a JSON object in {path}")
    return data


def _problem(data: dict) -> Problem:
    if not {"c", "R", "u", "v"} <= data.keys() or not isinstance(data["c"], list):
        raise ValueError("Expected an array c and integer R, u and v")
    return Problem(tuple(data["c"]), data["R"], data["u"], data["v"],
                   data.get("h", 2), data.get("h_y"))


def _saarland(data: dict) -> Problem:
    def table(year: str):
        rows = data.get("published_"+year)
        if (not isinstance(rows, list) or len(rows) != 3 or
                not all(isinstance(row, list) and len(row) == 12 and
                        all(type(x) is int and x >= 0 for x in row) for row in rows)):
            raise ValueError(f"Expected three rows of twelve counts for {year}")
        totals, x, y = rows
        if totals != [a+b for a, b in zip(x, y)] or not sum(x) or not sum(y):
            raise ValueError(f"Inconsistent published margins for {year}")
        return totals, x, y

    _, x0, y0 = table("2024")
    c, x, y = table("2025")
    return Problem(tuple(c), sum(x), sum(x)*peak(x0, 2)//sum(x0),
                   sum(y)*peak(y0, 2)//sum(y0))


def _one_based(cols):
    return [i+1 for i in cols]


def _answers(path: Path, expected: tuple[int, ...]) -> dict[int, int]:
    data = _read(path)
    if set(data) != {str(j+1) for j in expected}:
        raise ValueError(f"Expected exactly these one-based column numbers {_one_based(expected)}")
    return {int(j)-1: value for j, value in data.items()}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--input", type=Path, help="JSON with c, R, u, v. Default is the seven-month example.")
    source.add_argument("--saarland", type=Path, help="Compute the public problem from saarland.json")
    parser.add_argument("--answers", type=Path, help="JSON object of first-batch x replies")
    parser.add_argument("--second-answers", type=Path, help="JSON object of second-batch x replies")
    args = parser.parse_args(argv)
    if args.second_answers and not args.answers:
        parser.error("--second-answers requires --answers")
    try:
        if args.input:
            problem = _problem(_read(args.input))
        elif args.saarland:
            problem = _saarland(_read(args.saarland))
        else:
            problem = Problem((4, 3, 3, 2, 2, 1, 1), 6, 5, 5)
        plan = construct(problem)
        cfg = plan.configuration
        report = {
            "P": len(plan.prefix),
            "pivot": plan.prefix[-1]+1,
            "configuration": (None if cfg is None else
                              {"row": cfg.row, "a": cfg.a+1, "W": _one_based(cfg.W),
                               "t": cfg.t, "b": cfg.W[0]+1}),
            "first_batch": _one_based(plan.first_batch),
        }
        if args.answers:
            first = _answers(args.answers, plan.first_batch)
            final = plan.second_batch(first)
            report["second_batch"] = _one_based(final)
            if not final or args.second_answers:
                last = _answers(args.second_answers, final) if args.second_answers else {}
                report["decision"] = plan.decision(first, last)
        print(json.dumps(report, indent=2))
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
