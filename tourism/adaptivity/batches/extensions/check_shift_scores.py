"""Verify the relabelled decision panel and its case-level comparison.

All questions and answers here are synthetic. The input graphs and optimal
answers can be regenerated. Model scores and token counts are observations.
Python 3.10+, standard library. SPDX-License-Identifier: MIT
"""
from collections import Counter
import json

from check_decisions import check, paired, report
from decision_bank import load
from decision_shift import ARMS, prepare
from score_decisions import grade, self_test


def decoded(row, case, labels):
    """Recalculate each strict score from the published decoded choice."""
    item = check(row, case, ARMS)
    col, depth = row["decoded_column"], row["predicted_depth"]
    if not item["valid"]:
        assert col == depth == ""
        return item, None
    assert col in labels and col not in case["known"]
    answer = json.dumps(dict(column=labels[col], depth=int(depth)))
    score = grade(case, labels, row["finish"], answer)
    assert score == (int(row["regret"]), int(row["depth_delta"]))
    assert item["both"] == (col == case["optimal"] and depth == case["depth"])
    return item, (col, int(depth))


def panel_results(cases, data, predictions):
    keys = sorted(cases)
    result = {}
    for kind in ("full", "compact"):
        a, b = kind + "_a", kind + "_b"
        successes = [sum(data[k, arm]["both"] for arm in (a, b)) for k in keys]
        valid = [k for k in keys if predictions[k, a] and predictions[k, b]]
        same = sum(predictions[k, a] == predictions[k, b] for k in valid)
        columns = sum(predictions[k, a][0] == predictions[k, b][0] for k in valid)
        always = [s == 2 for s in successes]
        tokens = [data[k, a]["tokens"] + data[k, b]["tokens"] for k in keys]
        by_depth = Counter(int(cases[k]["depth"]) for k, ok in zip(keys, always) if ok)
        observed = (successes.count(2), successes.count(1), successes.count(0),
                    len(valid), columns, same, sum(tokens), by_depth[4], by_depth[5])
        assert observed == {
            "full": (60, 16, 4, 74, 64, 61, 1141686, 54, 6),
            "compact": (68, 12, 0, 77, 71, 68, 636273, 56, 12),
        }[kind]
        result[kind] = always, tokens
        print(kind, "both, once, neither", [successes.count(i) for i in (2, 1, 0)],
              "both valid", len(valid), "same decoded column", columns, "same answer", same,
              "tokens", sum(tokens), "both by depth", dict(by_depth))
    start, before = result["full"]
    end, after = result["compact"]
    win, loss, p = paired(start, end)
    saved = [x-y for x, y in zip(before, after, strict=True)]
    assert sum(x > 0 for x in saved) == 78
    assert sum(end) - sum(start) == win-loss
    print("compact minus full", sum(end)-sum(start), "gained", win, "lost", loss,
          "paired p", p, "fewer tokens on", sum(x > 0 for x in saved),
          "saved", sum(saved), "fraction", sum(saved)/sum(before))
    common = [k for k in keys if all(data[k, a]["valid"] for a in ARMS)]
    complete = [sum(all(data[k, a]["both"] for a in ARMS if a.startswith(kind))
                    for k in common) for kind in ("full", "compact")]
    assert (len(common), complete) == (71, [58, 62])
    print("valid in all four", len(common), "twice correct", complete)
    return sum(start), sum(end), win, loss, p, sum(saved)


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")
    self_test()
    cases = {r["id"]: r for r in load("decision-shift.csv")}
    maps, prompts = prepare()
    assert len(cases) == 80 and maps.keys() == prompts.keys()
    data, predictions = {}, {}
    for row in load("shift-scores.csv"):
        key = row["id"], row["arm"]
        assert key not in data and row["panel"] == "shift"
        data[key], predictions[key] = decoded(row, cases[key[0]], maps[key])
    assert len(data) == 320 and data.keys() == prompts.keys()
    totals = report("shift", cases, {k: k for k in cases}, data, ARMS)
    results = panel_results(cases, data, predictions)
    assert totals == dict(full_a=(78, 72, 73, 70, 71, 1, 577871, 70),
                          full_b=(75, 67, 70, 66, 67, 3, 563815, 66),
                          compact_a=(78, 76, 74, 74, 75, 1, 319759, 74),
                          compact_b=(79, 75, 76, 74, 75, 0, 316514, 74))
    assert results == (60, 68, 18, 10, 0.1849333420395851, 505413)
    print("PASS", len(data), "matched scores")


if __name__ == "__main__":
    main()
