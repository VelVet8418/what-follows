"""Certify the minimum counts in MINIMAL.md using only the supplied aggregate data."""

import json
from pathlib import Path

from verify import CHINA, INDICES, PHONE, check_pair, require, unique_object


# Pair each other product with a different other segment. Indices are zero based.
PARTNERS = [(1, 0), (2, 1), (3, 3), (4, 4)]
TARGET = (PHONE, CHINA)
OTHER_CELLS = {(i, j) for i in INDICES for j in INDICES if (i, j) != TARGET}
LEVELS = {(year, i, j) for year in (0, 1) for i, j in OTHER_CELLS}


def perturb(anchor, year, partner, step):
    """Change one year by a signed unit on the four corners of a rectangle."""
    pair = [[row[:] for row in table] for table in anchor]
    i, j = partner
    table = pair[year]
    table[PHONE][CHINA] += step
    table[i][j] += step
    table[PHONE][j] -= step
    table[i][CHINA] -= step
    return pair


def level(pair, q):
    year, i, j = q
    return pair[year][i][j]


def difference(pair, q):
    i, j = q
    return pair[1][i][j] - pair[0][i][j]


def signed_alternatives(anchor, annual, year, partner):
    """Return two feasible worlds in which target changes are exactly -1 and +1."""
    worlds = []
    for delta in (-1, 1):
        pair = perturb(anchor, year, partner, delta if year == 1 else -delta)
        got = check_pair(pair, annual, True, 6, "unit perturbation")
        require(got == delta, "Incorrect target change")
        worlds.append(pair)
    return worlds


def separating_queries(worlds, questions, read):
    low, high = worlds
    return {q for q in questions if read(low, q) != read(high, q)}


def disjoint_count(groups):
    """Each successful fixed plan has to ask at least once in every disjoint group."""
    seen = set()
    for group in groups:
        require(group and seen.isdisjoint(group), "Separation groups must be nonempty and disjoint")
        seen.update(group)
    return len(groups)


def counterexample(plan, witnesses):
    """Return a pair of opposite signs with identical responses to a short plan."""
    for group, worlds in witnesses:
        if group.isdisjoint(plan):
            return worlds
    raise ValueError("This plan meets all separation groups. No conclusion follows from that alone.")


def main():
    with Path(__file__).with_name("apple.json").open(encoding="utf-8") as stream:
        case = json.load(stream, object_pairs_hook=unique_object)
    annual = case["annual"]
    anchor = [case["synthetic_tables"][key] for key in case["examples"]["unchanged"]]
    require(check_pair(anchor, annual, True, 6, "tie") == 0, "Expected a feasible tie")

    level_witnesses, delta_witnesses = [], []
    trials = [anchor]
    for year in (0, 1):
        for i, j in PARTNERS:
            worlds = signed_alternatives(anchor, annual, year, (i, j))
            trials.extend(worlds)
            support = {(PHONE, j), (i, CHINA), (i, j)}
            raw = separating_queries(worlds, LEVELS, level)
            shifts = separating_queries(worlds, OTHER_CELLS, difference)
            require(raw == {(year, r, c) for r, c in support}, "Unexpected annual differences")
            require(shifts == support, "Unexpected year-over-year differences")
            level_witnesses.append((raw, worlds))
            if year == 1:
                delta_witnesses.append((shifts, worlds))

    level_lb = disjoint_count([s for s, _ in level_witnesses])
    delta_lb = disjoint_count([s for s, _ in delta_witnesses])
    print(f"Checked a tie and {len(trials) - 1} feasible unit perturbations.")
    print(f"Disjoint groups require at least {level_lb} annual levels or {delta_lb} changes.")

    # Sufficient plans follow from the worldwide iPhone row sum identity.
    columns = [j for j in INDICES if j != CHINA]
    delta_plan = [(PHONE, j) for j in columns]
    level_plan = [(year, PHONE, j) for year in (0, 1) for j in columns]
    require(len(level_plan) == level_lb and len(delta_plan) == delta_lb, "Plan lengths differ")
    global_delta = annual["2025"]["products"][PHONE] - annual["2024"]["products"][PHONE]
    for keys in case["examples"].values():
        trials.append([case["synthetic_tables"][key] for key in keys])
    for pair in trials:
        target = difference(pair, TARGET)
        from_changes = global_delta - sum(difference(pair, q) for q in delta_plan)
        other_growth = sum((1 if q[0] else -1) * level(pair, q) for q in level_plan)
        require(from_changes == global_delta - other_growth == target, "Row identity failed")
    print(f"Plans of sizes {len(level_plan)} and {len(delta_plan)} recover the exact change.")

    for plan, witnesses, read, label in [
        (level_plan[:-1], level_witnesses, level, "annual levels"),
        (delta_plan[:-1], delta_witnesses, difference, "changes"),
    ]:
        low, high = counterexample(set(plan), witnesses)
        answers = [read(low, q) for q in plan]
        require(answers == [read(high, q) for q in plan], "Responses must agree")
        print(f"Same {len(plan)} {label} {answers} allow changes -1 and +1.")


if __name__ == "__main__":
    main()
