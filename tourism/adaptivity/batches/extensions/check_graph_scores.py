"""Check all graph variants, matched score records and paired arithmetic offline.

No model responses or credentials are required. Python 3.10+.
SPDX-License-Identifier: MIT
"""
from check_decisions import check, paired, report
from decision_bank import load
from decision_graphs import ARMS, prepare
from score_decisions import self_test


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")
    self_test()
    cases = {r["id"]: r for r in load("decision-holdout.csv")}
    maps, prompts = prepare()
    assert len(cases) == 72 and cases.keys() == maps.keys()
    records = load("graph-scores.csv")
    assert len(records) == len(prompts) == 288
    data = {}
    for row in records:
        key = row["id"], row["arm"]
        assert row["panel"] == "graphs" and key not in data
        data[key] = check(row, cases[key[0]], ARMS)
    assert data.keys() == prompts.keys()
    # check_decisions.py separately verifies one distinct original signature
    # per held-out state. Equal case weights are therefore appropriate here.
    totals = report("graphs", cases, {k: k for k in cases}, data, ARMS)
    assert totals == dict(full=(72, 71, 70, 69, 69, 0, 312565, 53),
                          ordered=(71, 69, 68, 66, 66, 0, 284834, 52),
                          pruned=(70, 69, 68, 67, 67, 1, 260428, 53),
                          pruned_ordered=(66, 65, 65, 65, 69, 2, 224687, 51))
    first, last = ARMS[0], ARMS[-1]
    assert paired(*([data[k, arm]["both"] for k in cases] for arm in (first, last))) == (
        3, 7, 0.34375)
    common = [k for k in cases if data[k, first]["valid"] and data[k, last]["valid"]]
    assert len(common) == 66
    assert [sum(data[k, arm]["both"] for k in common) for arm in (first, last)] == [63, 65]
    saved = [data[k, first]["tokens"] - data[k, last]["tokens"] for k in cases]
    print("Fewer tokens on", sum(s > 0 for s in saved), "of", len(cases),
          "cases, saving", sum(saved), "tokens in total")
    print("PASS", len(records), "graph scores")


if __name__ == "__main__":
    main()
