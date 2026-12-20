"""Verify the cut criterion's hypotheses and enumerate the smallest Apple plans.

Place beside apple.json and verify.py. Uses only Python 3.10+ standard library.
"""

from itertools import combinations, permutations, product
import json
from pathlib import Path

from verify import CHINA, INDICES, PHONE, check_pair, require, unique_object, verify_case


TARGET = (PHONE, CHINA)
ROW = {(PHONE, j) for j in INDICES if j != CHINA}
COLUMN = {(i, CHINA) for i in INDICES if i != PHONE}
OTHERS = tuple(e for e in product(INDICES, repeat=2) if e != TARGET)


def simple_paths():
    """All simple paths from the target row to its column without the target."""
    rows = tuple(i for i in INDICES if i != PHONE)
    columns = tuple(j for j in INDICES if j != CHINA)
    for k in range(1, min(len(rows), len(columns)) + 1):
        for rr in permutations(rows, k):
            for cc in permutations(columns, k):
                # Alternate row-to-column and column-to-row steps.
                edges = []
                start = PHONE
                for r, c in zip(rr, cc):
                    edges.extend(((start, c), (r, c)))
                    start = r
                edges.append((start, CHINA))
                yield tuple(edges)


def shifted(anchor, path, year, change):
    """Make target change equal to +1 or -1 by altering one year only."""
    pair = [[row.copy() for row in table] for table in anchor]
    amount = change if year == 1 else -change
    pair[year][PHONE][CHINA] += amount
    for n, (i, j) in enumerate(path):
        pair[year][i][j] += -amount if n % 2 == 0 else amount
    return pair


def verify_path(anchor, annual, path):
    for year, direction in product((0, 1), (-1, 1)):
        pair = shifted(anchor, path, year, direction)
        result = check_pair(pair, annual, True, 6, "cycle move")
        require(result == direction, "Move gave the wrong direction")
        changed = {(s, i, j) for s in (0, 1) for i, j in OTHERS
                   if pair[s][i][j] != anchor[s][i][j]}
        require(changed == {(year, i, j) for i, j in path},
                "Move changed a different set of annual answers")
        deltas = {(i, j) for i, j in OTHERS
                  if pair[1][i][j] - pair[0][i][j] != anchor[1][i][j] - anchor[0][i][j]}
        require(deltas == set(path), "Move changed a different set of change answers")


def disconnected(plan):
    """Reachable vertices after removing the plan and the target edge."""
    open_edges = set(OTHERS) - set(plan)
    rows, cols = {PHONE}, set()
    while True:
        old_size = len(rows) + len(cols)
        cols.update(j for i, j in open_edges if i in rows)
        rows.update(i for i, j in open_edges if j in cols)
        if old_size == len(rows) + len(cols):
            return CHINA not in cols


def main():
    with Path(__file__).with_name("apple.json").open(encoding="utf-8") as source:
        case = json.load(source, object_pairs_hook=unique_object)
    verify_case(case)
    anchor = [case["synthetic_tables"][name] for name in case["examples"]["unchanged"]]
    require(check_pair(anchor, case["annual"], True, 6, "tie") == 0, "Expected a tie")
    paths = list(simple_paths())
    require(len(paths) == len(set(paths)) == 1312, "Unexpected simple path count")
    for p in paths:
        verify_path(anchor, case["annual"], p)
    print(f"Checked {len(paths):,} simple paths and {4 * len(paths):,} signed single-year moves.")

    # Check the graph test independently against the explicit list of paths.
    small_cuts = []
    tested = 0
    for size in range(5):
        for plan in combinations(OTHERS, size):
            by_graph = disconnected(plan)
            observed = set(plan)
            by_paths = all(not observed.isdisjoint(p) for p in paths)
            require(by_graph == by_paths, "Reachability and path tests disagree")
            tested += 1
            if by_graph:
                small_cuts.append(observed)
    require(len(small_cuts) == 2 and ROW in small_cuts and COLUMN in small_cuts,
            "The minimum cuts differ from the two predicted choices")
    print(f"Checked {tested:,} sets of up to four positions.")
    print("Change menu: 2 smallest sets, each with 4 figures.")
    print("Annual menu: 4 smallest sets, each with 8 figures.")


if __name__ == "__main__":
    main()
