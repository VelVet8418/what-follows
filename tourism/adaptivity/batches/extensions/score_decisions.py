"""Score a complete arm of the synthetic decision benchmark without a network.

One JSON line per input, with id, arm, finish and text. The text field holds
the original response string with the displayed letters. See DECISIONS.md.
SPDX-License-Identifier: MIT
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

from decision_bank import load
from decision_graphs import ARMS as GRAPH_ARMS, cases
from decision_panel import ARMS, graph_prompt, holdout, panel
from decision_shift import ARMS as SHIFT_ARMS, cases as shift_cases

PANELS = {
    "initial": (ARMS, 144),
    "holdout": (ARMS, 72),
    "graphs": (GRAPH_ARMS, 72),
    "shift": (SHIFT_ARMS, 80),
    "factor": (tuple(f"{k}_{m}" for k in ("full","ordered","pruned","compact") for m in "ab"),128),
}


def unique(pairs):
    result = dict(pairs)
    if len(result) != len(pairs):
        raise ValueError("Repeated JSON key")
    return result


def grade(row, labels, finish, text):
    """Return (excess first-question cost, signed depth error), or None."""
    if finish != "stop" or not isinstance(text, str):
        return None
    try:
        answer = json.loads(text, object_pairs_hook=unique)
    except (ValueError, RecursionError):
        return None
    if type(answer) is not dict or set(answer) != {"column", "depth"}:
        return None
    col, depth = answer["column"], answer["depth"]
    if type(col) is not str or type(depth) is not int:
        return None
    inverse = {b: a for a, b in labels.items()}
    if col not in inverse or inverse[col] in row["known"]:
        return None
    if not 1 <= depth <= 8 - len(row["known"]):
        return None
    value = int(row["depth"])
    return int(row["cost_" + inverse[col]]) - value, depth - value


def reference(name, arm=None):
    if name == "factor":
        from decision_factor import ARMS as FACTOR_ARMS, cases as factor_cases
        assert FACTOR_ARMS == PANELS["factor"][0]
        for row, maps, texts, _, _, _ in factor_cases():
            yield row, maps[arm[-1]], {arm: texts[arm]}
        return
    if name == "shift":
        if arm not in SHIFT_ARMS:
            raise ValueError(f"Select one of {SHIFT_ARMS}")
        for row, maps, versions in shift_cases():
            yield row, maps[arm[-1]], {arm: graph_prompt(versions[arm][0])}
        return
    if name == "graphs":
        for row, labels, versions in cases():
            yield row, labels, {a: graph_prompt(g) for a, g in versions.items()}
        return
    if name == "initial":
        rows = {r["id"]: r for r in load() if r["panel"] == "1"}
        generate = panel
    elif name == "holdout":
        rows = {r["id"]: r for r in load("decision-holdout.csv")}
        generate = holdout
    else:
        raise ValueError("Unknown panel")
    for key, texts, labels, _, _ in generate():
        yield rows[key], labels, texts


def read(path, arm):
    records = {}
    with path.open(encoding="utf-8-sig") as stream:
        for number, line in enumerate(stream, 1):
            row = json.loads(line, object_pairs_hook=unique)
            if not isinstance(row, dict) or row.get("arm") != arm:
                raise ValueError(f"Expected only arm {arm} at line {number}")
            key = row.get("id")
            if not isinstance(key, str) or key in records:
                raise ValueError(f"Missing or repeated id at line {number}")
            if row.get("finish") not in ("stop", "length", "error") or "text" not in row:
                raise ValueError(f"Unknown finish or missing text at line {number}")
            records[key] = row
    return records


def evaluate(name, arm, records):
    arms, size = PANELS[name]
    if arm not in arms:
        raise ValueError(f"Select one of {arms}")
    seen = set()
    counts = Counter()
    by_depth = Counter()
    correct = Counter()
    for row, labels, prompts in reference(name, arm):
        key = row["id"]
        if key not in records:
            raise ValueError(f"No response for {key}. Record service failures as finish=error.")
        assert key not in seen
        seen.add(key)
        item = records[key]
        if "prompt_sha" in item:
            expected = sha256(prompts[arm].encode("utf8")).hexdigest()
            if item["prompt_sha"] != expected:
                raise ValueError(f"Different input for {key}")
        score = grade(row, labels, item["finish"], item["text"])
        depth = int(row["depth"])
        counts["cases"] += 1
        counts["valid"] += score is not None
        counts["length"] += item["finish"] == "length"
        counts["error"] += item["finish"] == "error"
        counts["column"] += score is not None and score[0] == 0
        counts["depth"] += score is not None and score[1] == 0
        counts["both"] += score == (0, 0)
        by_depth[depth] += 1
        correct[depth] += score == (0, 0)
    if records.keys() != seen:
        raise ValueError(f"{len(records.keys() - seen)} unexpected ids")
    assert len(seen) == size
    return dict(panel=name, arm=arm, **counts,
                by_depth={d: dict(both=correct[d], cases=by_depth[d]) for d in sorted(by_depth)})


def self_test():
    # Relabel nontrivially, with two correct answers and a known column.
    row = dict(known="A", depth="2", cost_B="2", cost_C="2", cost_D="3")
    labels = dict(A="D", B="C", C="A", D="B")

    def test(text, finish="stop"):
        return grade(row, labels, finish, text)

    for col in "AC":
        assert test(json.dumps(dict(column=col, depth=2))) == (0, 0)
    assert test('{"column":"B","depth":1}') == (1, -1)
    good = '{"column":"C","depth":2}'
    assert test(good, "length") is None and test(good, "error") is None
    for text in [None, [], "", "[]", good + good, "prose " + good,
                 '{"column":"C","depth":2,"extra":0}', '{"column":"C","depth":2,"depth":2}',
                 '{"column":"D","depth":2}', '{"column":"C","depth":true}',
                 '{"column":"C","depth":8}', '{"column":"C","depth":2.0}',
                 '{"column":[],"depth":2}']:
        assert test(text) is None
    print("PASS strict scoring, relabelled ties and invalid outputs")


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("panel", nargs="?", choices=list(PANELS))
    parser.add_argument("arm", nargs="?")
    parser.add_argument("file", type=Path, nargs="?")
    args = parser.parse_args()
    if args.self_test:
        self_test()
    elif not (args.panel and args.arm and args.file):
        parser.error("Provide a panel, arm and JSONL file, or --self-test")
    else:
        result = evaluate(args.panel, args.arm, read(args.file, args.arm))
        print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
