"""DEC0 Top-2 decision. Check the actual certificate and a worst-case adversary.

Run beside eu27.csv with Python 3.10 or later. Standard library only.
"""

import csv
from itertools import combinations
from pathlib import Path


MONTHS = tuple(range(1, 13))
SUMMER = {6, 7, 8}


def check(truth, message):
    if not truth:
        raise ValueError(message)


def read_snapshot(path):
    rows = {}
    with path.open(encoding="utf-8", newline="") as stream:
        for line in csv.DictReader(stream):
            if line["geo"] != "DEC0" or line["year"] not in ("2024", "2025"):
                continue
            key = int(line["year"]), line["residence"]
            check(key not in rows and not line["flags"], "Duplicate row or status flag")
            x = {m: int(line[f"M{m:02}"]) for m in MONTHS}
            check(min(x.values()) >= 0 and sum(x.values()) == int(line["TOTAL"]) > 0,
                  "Inconsistent monthly counts")
            rows[key] = x
    for year in (2024, 2025):
        for m in MONTHS:
            check(rows[year, "TOTAL"][m] == rows[year, "DOM"][m] + rows[year, "FOR"][m],
                  "Residence rows do not add up")
    return rows


def peak(row):
    return max(row[i] + row[j] for i, j in combinations(MONTHS, 2))


def main():
    rows = read_snapshot(Path(__file__).with_name("eu27.csv"))
    counts = rows[2025, "TOTAL"]
    reported = rows[2025, "FOR"]
    totals = {g: sum(rows[2025, g].values()) for g in ("DOM", "FOR")}
    caps = {g: totals[g] * peak(rows[2024, g]) // sum(rows[2024, g].values())
            for g in totals}
    check(totals == {"DOM": 2007241, "FOR": 529019}, "Annual totals changed")
    check(caps == {"DOM": 443043, "FOR": 137871}, "Thresholds changed")

    def directions(foreign):
        domestic = {m: counts[m] - foreign[m] for m in MONTHS}
        for group, row in (("DOM", domestic), ("FOR", foreign)):
            check(min(row.values()) >= 0 and sum(row.values()) == totals[group],
                  "Infeasible completion")
        return peak(domestic) > caps["DOM"], peak(foreign) > caps["FOR"]

    # Retrospective certificate. A pair in each group already clears its cap.
    check(directions(reported) == (True, True), "The published table has changed")
    check(counts[6] - reported[6] + counts[8] - reported[8] > caps["DOM"]
          and reported[7] + reported[8] > caps["FOR"], "Summer proof failed")
    refuted = 0
    for size in range(4):
        for revealed in combinations(MONTHS, size):
            if set(revealed) == SUMMER:
                continue
            missing = min(SUMMER.difference(revealed))
            spare = min({1, 2, 3, 4}.difference(revealed))
            move = 8000 if missing == 6 else -12000
            alternative = reported.copy()
            alternative[missing] += move
            alternative[spare] -= move
            check(all(alternative[m] == reported[m] for m in revealed),
                  "Changed an observed month")
            check(not all(directions(alternative)), "Failed to refute a candidate")
            refuted += 1
    check(refuted == 298, "Unexpected subset count")
    print("Published answers: June, July and August suffice. Rejected 298 other sets of size 0-3.")

    # Ten distinct questions. All answers after the first are identical in FOR.
    # Only the first question and the two remaining months matter for feasibility.
    histories = 0
    for first in MONTHS:
        for a, b in combinations([m for m in MONTHS if m != first], 2):
            j, k = (b, a) if {first, a} == {7, 8} else (a, b)
            check({first, j} != {7, 8}, "High months must miss July or August")
            known = {m: (69000 if m == first else 39115) for m in MONTHS if m not in (j, k)}
            for step in (0, 1):
                reply = {**known, j: 68871 + step, k: 39113 - step}
                check(peak(reply) == caps["FOR"] + step, "Incorrect foreign peak")
                check(reply[7] + reply[8] <= 108115, "Domestic lower bound failed")
                check(directions(reply) == (True, bool(step)), "Wrong decision")
                check(all(reply[m] == known[m] for m in known), "Transcript changed")
            histories += 1
    check(histories == 660, "Missing histories")
    print("Worst case: two opposite answers for each of 660 choices of first and two hidden months.")
    print("Eleven distinct queries suffice because the final column follows from the row totals.")


if __name__ == "__main__":
    main()
