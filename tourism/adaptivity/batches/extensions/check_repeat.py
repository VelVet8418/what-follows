"""Recompute the prespecified repeat analysis on 80 matched cases.

Regenerates public input maps and grades decoded valid answers. No service
access is required. See REPEAT.md for assumptions and interpretation.
Python 3.10+, standard library. SPDX-License-Identifier: MIT
"""

from collections import Counter

from check_decisions import paired, report
from check_shift_scores import decoded
from decision_bank import load
from decision_shift import ARMS, prepare
from score_decisions import self_test


def read(panel, cases, maps):
    entries = {}
    for row in load(panel + "-scores.csv"):
        key = row["id"], row["arm"]
        assert row["panel"] == panel and key not in entries
        entries[key], _ = decoded(row, cases[key[0]], maps[key])
    assert len(entries) == 320 and entries.keys() == maps.keys()
    return entries


def grouped_signs(cases, ids, baseline, treatment, fields):
    """Exploratory sensitivity to exchanging labels for whole groups."""
    effects = Counter()
    for key, a, b in zip(ids, baseline, treatment, strict=True):
        group = tuple(cases[key][field] for field in fields)
        effects[group] += int(b) - int(a)
    distribution = Counter({0: 1})
    for delta in effects.values():
        if not delta:
            continue
        next_counts = Counter()
        for total, count in distribution.items():
            next_counts[total + delta] += count
            next_counts[total - delta] += count
        distribution = next_counts
    n = sum(x != 0 for x in effects.values())
    assert sum(distribution.values()) == 2**n
    threshold = abs(sum(effects.values()))
    extreme = sum(count for k, count in distribution.items() if abs(k) >= threshold)
    return len(effects), n, extreme / 2**n


def compare(cases, panels):
    ids = sorted(cases)
    results = {}
    for kind in ("full", "compact"):
        observations = [
            [panel[key, kind + suffix] for panel in panels for suffix in ("_a", "_b")]
            for key in ids
        ]
        scores = [[int(o["both"]) for o in items] for items in observations]
        first = [bool(a and b) for a, b, _, _ in scores]
        second = [bool(c and d) for _, _, c, d in scores]
        always = [all(row) for row in scores]
        tokens = [sum(t["tokens"] for t in items) for items in observations]
        stops = sum(t["length"] for items in observations for t in items)
        same = [(a == c) + (b == d) for a, b, c, d in scores]
        cross = [(a == d) + (b == c) for a, b, c, d in scores]
        diff = [x - y for x, y in zip(same, cross, strict=True)]
        assert diff == [2 * (a - b) * (c - d) for a, b, c, d in scores]
        depth = Counter(int(cases[k]["depth"]) for k, ok in zip(ids, always) if ok)
        counts = Counter(sum(row) for row in scores)
        histogram = [counts[i] for i in range(5)]
        assert sum(histogram) == 80 and histogram[4] == sum(always)
        agreement = sum(same), sum(cross), diff.count(2), diff.count(-2)
        summary = (
            sum(first),
            sum(second),
            sum(always),
            depth[4],
            depth[5],
            sum(tokens),
            stops,
            agreement,
            histogram,
        )
        print(
            kind,
            "both in run 1, both in run 2, all four, by depth 4 and 5,"
            " tokens, stops, agreement (same, crossed, positive, negative),"
            " histogram 0 to 4",
            summary,
        )
        results[kind] = first, second, always, tokens, summary
    before, after = results["full"], results["compact"]
    for i, name in enumerate(("first", "second", "all four")):
        gain, loss, p = paired(before[i], after[i])
        assert gain - loss == sum(after[i]) - sum(before[i])
        print(
            name, sum(before[i]), sum(after[i]), "gained", gain, "lost", loss, "exact sign p", p
        )
    saved = [x - y for x, y in zip(before[3], after[3], strict=True)]
    print(
        "tokens saved",
        sum(saved),
        "fraction",
        sum(saved) / sum(before[3]),
        "positive",
        sum(x > 0 for x in saved),
        "of",
        len(ids),
    )
    for fields, expected in (
        (("capacities", "R", "U", "V"), (50, 28, 0.021863974630832672)),
        (("capacities",), (33, 18, 0.0909881591796875)),
    ):
        result = grouped_signs(cases, ids, before[2], after[2], fields)
        assert result == expected
        print("exploratory grouping", fields, "groups, nonzero, sign-flip p", result)
    return before[4], after[4], gain, loss, p, sum(saved), sum(x > 0 for x in saved)


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")
    self_test()
    cases = {r["id"]: r for r in load("decision-shift.csv")}
    maps, prompts = prepare()
    assert len(cases) == 80 and maps.keys() == prompts.keys()
    panels = [read(panel, cases, maps) for panel in ("shift", "repeat")]
    totals = report("repeat", cases, {k: k for k in cases}, panels[1], ARMS)
    results = compare(cases, panels)
    assert totals == dict(
        full_a=(77, 73, 75, 71, 71, 2, 566614, 71),
        full_b=(75, 66, 74, 65, 66, 3, 559788, 65),
        compact_a=(78, 74, 74, 74, 76, 0, 316900, 74),
        compact_b=(79, 79, 78, 78, 78, 0, 332072, 78),
    )
    assert results == (
        (60, 57, 47, 45, 2, 2268088, 9, (126, 122, 5, 3), [0, 2, 11, 20, 47]),
        (68, 72, 62, 51, 11, 1285245, 1, (142, 142, 1, 1), [0, 0, 2, 16, 62]),
        26,
        11,
        0.020073851919732988,
        982843,
        80,
    )
    print("PASS two runs of 320 observations on the same 80 cases")


if __name__ == "__main__":
    main()
