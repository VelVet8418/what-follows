"""Smallest additional full-column disclosures certifying every target's rise.

All row and column numbers in the public API are one-based. Counts refer to
the exact supplied integer table. No third-party packages or network calls.
Copyright (c) 2026 What Follows contributors. MIT license.
"""
import argparse
from itertools import combinations
import json
from pathlib import Path


def _counts(row, name):
    values = tuple(row)
    if any(type(x) is not int or x < 0 for x in values):
        raise ValueError(f"{name} must contain nonnegative integer counts")
    return values


def _ids(values, limit, name):
    ids = tuple(values)
    if (any(type(i) is not int or not 1 <= i <= limit for i in ids)
            or len(set(ids)) != len(ids)):
        raise ValueError(f"{name} must be distinct indices from 1 to {limit}")
    return tuple(sorted(ids))


def _top_sum(row, h):
    return sum(sorted(row, reverse=True)[:h])


def water_fill(mass, limits):
    """Return a least-concentrated integer allocation under per-cell limits."""
    limits = _counts(limits, "limits")
    if type(mass) is not int or not 0 <= mass <= sum(limits):
        raise ValueError("Integer mass must be between zero and total capacity")
    order = sorted(range(len(limits)), key=limits.__getitem__)
    out = [0] * len(limits)
    for pos, j in enumerate(order):
        level, extra = divmod(mass, len(order) - pos)
        if limits[j] <= level:
            out[j] = limits[j]
            mass -= limits[j]
        else:
            # Remaining limits are all at least level + 1.
            for k, col in enumerate(order[pos:]):
                out[col] = level + (k < extra)
            break
    return tuple(out)


class Audit:
    """Retrospective disclosure audit for group-by-period tables.

    Provide group rows only, in the same order in the two years. Every
    current row total and current column total is public. The actual cells
    simulate truthful replies to queries about entire current columns.
    """

    def __init__(self, baseline, current, h=2, groups=None):
        old = tuple(_counts(row, "baseline") for row in baseline)
        now = tuple(_counts(row, "current") for row in current)
        if not now or not now[0] or len(old) != len(now):
            raise ValueError("Expected two nonempty tables of the same shape")
        n, m = len(now), len(now[0])
        if any(len(row) != m for row in old + now):
            raise ValueError("Both tables must be rectangular and of the same shape")
        if type(h) is not int or not 1 <= h <= m:
            raise ValueError("h must be an integer between 1 and the column count")
        self.h = h
        self.groups = _ids(range(1, n + 1) if groups is None else groups, n, "groups")
        if not self.groups:
            raise ValueError("Specify at least one target group")
        self._table = now
        self.rows = tuple(map(sum, now))
        self.columns = tuple(map(sum, zip(*now)))
        self.caps = {}
        for i in self.groups:
            prev = old[i - 1]
            total = self.rows[i - 1]
            if not sum(prev) or not total:
                raise ValueError("A target share needs positive totals in both years")
            # The greatest current Top-h count consistent with no strict rise.
            self.caps[i] = total * _top_sum(prev, h) // sum(prev)

    def _least_row(self, group, fixed):
        """For this row only, use the margins and the disclosed values."""
        row = self._table[group - 1]
        rest = [j for j in range(len(row)) if j + 1 not in fixed]
        left = self.rows[group - 1] - sum(row[j - 1] for j in fixed)
        filled = iter(water_fill(left, (self.columns[j] for j in rest)))
        return tuple(row[j] if j + 1 in fixed else next(filled)
                     for j in range(len(row)))

    def minimum_counts(self, known=()):
        """Sharp lower Top-h count for each target, possibly in different tables."""
        fixed = frozenset(_ids(known, len(self.columns), "known columns"))
        return {i: _top_sum(self._least_row(i, fixed), self.h) for i in self.groups}

    def counterexample(self, group, known=()):
        """A compatible table where this target does not rise, or None if forced."""
        if type(group) is not int or group not in self.groups:
            raise ValueError("Choose one of the specified target groups")
        fixed = frozenset(_ids(known, len(self.columns), "known columns"))
        smallest = self._least_row(group, fixed)
        if _top_sum(smallest, self.h) > self.caps[group]:
            return None
        rest = [j for j in range(len(self.columns)) if j + 1 not in fixed]
        capacity = [c - x for c, x in zip(self.columns, smallest)]
        result = []
        for i, row in enumerate(self._table, 1):
            if i == group:
                result.append(smallest)
                continue
            built = [x if j in fixed else 0 for j, x in enumerate(row, 1)]
            left = self.rows[i - 1] - sum(built)
            for j in rest:
                used = min(left, capacity[j])
                built[j] = used
                capacity[j] -= used
                left -= used
            if left:
                raise ArithmeticError("Inconsistent residual margins")
            result.append(tuple(built))
        return tuple(result)

    def minimum_questions(self, known=()):
        """All shortest extra column sets. ((),) means done, () means impossible."""
        fixed = _ids(known, len(self.columns), "known columns")
        if any(_top_sum(self._table[i - 1], self.h) <= self.caps[i] for i in self.groups):
            return ()
        free = [j for j in range(1, len(self.columns) + 1) if j not in fixed]
        # If one column remains, the row totals already determine it.
        for size in range(max(1, len(free))):
            answers = []
            for extra in combinations(free, size):
                counts = self.minimum_counts(fixed + extra)
                if all(counts[i] > self.caps[i] for i in self.groups):
                    answers.append(extra)
            if answers:
                return tuple(answers)
        raise ArithmeticError("A completely determined table must certify true rises")


def summarize(baseline, current, h=2, groups=None, known=()):
    """Return a JSON-ready result. The first optimum includes checkable bounds."""
    audit = Audit(baseline, current, h, groups)
    known = _ids(known, len(audit.columns), "known columns")
    optimal = audit.minimum_questions(known)
    return {
        "h": h, "group_numbers": audit.groups, "known_columns": known,
        "nonrise_caps": audit.caps,
        "minimum_extra_columns": len(optimal[0]) if optimal else None,
        "all_shortest_sets": optimal,
        "minimum_counts_at_first_set": (
            audit.minimum_counts(known + optimal[0]) if optimal else None),
    }


def eurostat_report():
    """Re-run the residence screen and the separate PL2 illustration offline."""
    if __package__:
        from .series import read, series, prepare, changes, reversal, pp
    else:
        from series import read, series, prepare, changes, reversal, pp

    db, names = read()
    results = []

    def append(geo, years, order, pair, scope):
        if None in pair or not reversal(changes(pair)):
            raise ValueError(f"Missing, inconsistent or changed comparison for {geo}")
        results.append({
            "geo": geo, "name": names[geo], "years": years, "scope": scope,
            "group_order": order, "delta_pp_total_then_groups": list(map(pp, changes(pair))),
            **summarize(pair[0][1:], pair[1][1:]),
        })

    for geo, kids, year, pair in series(db, names, "origin"):
        if reversal(changes(pair)):
            append(geo, (year, year + 1), kids, pair, "residence in one region")
    kids = ["PL21", "PL22"]
    years = (2023, 2025)
    pair = tuple(prepare(db, "PL2", kids, y, "34", "FOR") for y in years)
    append("PL2", years, kids, pair, "separate example, non-resident nights only")
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, help="JSON object with baseline, current and optional h, groups, known")
    args = parser.parse_args()
    result = (summarize(**json.loads(args.input.read_text(encoding="utf-8-sig")))
              if args.input else eurostat_report())
    print(json.dumps(result, indent=2, ensure_ascii=False))
