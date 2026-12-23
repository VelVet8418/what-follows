"""A paired graph experiment on 72 synthetic decision states.

Build all four prompts per case and check every root cost without any API.
Python 3.10+ and the standard library. SPDX-License-Identifier: MIT
"""
import argparse
from collections import Counter
from functools import cache
import json
from pathlib import Path

from decision_bank import Game, LETTERS, load
from decision_panel import Questions, digest, graph_prompt, inputs, manifest, solve

ARMS = ("full", "ordered", "pruned", "pruned_ordered")
MANIFEST = "72044c9653501ab31e19214b5e9454d0607b82f80f3bfcf52d3858e66f2e2234"


def reduce_graph(graph):
    """Discard dominated internal choices. The root keeps every question."""
    unique, nodes = {}, {}

    @cache
    def visit(i):
        options = {frozenset(visit(j) for j in opt) for opt in graph["nodes"][str(i)]}
        minimal = [tuple(sorted(opt)) for opt in options if not any(b < opt for b in options)]
        spec = tuple(sorted(minimal))
        if spec not in unique:
            label = len(unique) + 1
            unique[spec] = label
            nodes[str(label)] = [list(opt) for opt in spec]
        return unique[spec]

    # Label in postorder. Some nodes cease to be reachable after pruning.
    root = {k: sorted({visit(i) for i in opt}) for k, opt in graph["root"].items()}
    reachable = {i for opt in root.values() for i in opt}
    for i in range(len(nodes), 0, -1):
        if i in reachable:
            for opt in nodes[str(i)]:
                reachable.update(opt)
    return dict(root=root, nodes={str(i): nodes[str(i)] for i in sorted(reachable)})


def display(graph, key, ordered):
    """Hold choice and successor order fixed across the two numbering rules."""
    def priority(i):
        return digest("graph-layout-1", key, i)

    nodes = graph["nodes"]
    sequence = sorted(map(int, nodes), key=priority)
    if ordered:
        # Depth-first postorder respects all edges. No minimax costs are used.
        seen, post = set(), []

        def visit(i):
            if i in seen:
                return
            seen.add(i)
            for j in sorted({j for opt in nodes[str(i)] for j in opt}, key=priority):
                visit(j)
            post.append(i)

        for i in sequence:
            visit(i)
        sequence = post
    names = {old: new for new, old in enumerate(sequence, 1)}

    def rename(opt):
        return [names[i] for i in sorted(opt, key=priority)]

    root = {k: rename(opt) for k, opt in graph["root"].items()}
    rows = {str(names[i]): [rename(o) for o in sorted(nodes[str(i)], key=priority)] for i in sequence}
    if ordered:
        assert all(j < int(i) for i, opts in rows.items() for opt in opts for j in opt)
    return dict(root=root, nodes=rows)


def cases():
    for row in load("decision-holdout.csv"):
        key = row["id"]
        c = tuple(map(int, row["capacities"].split()))
        game = Game(c, *(int(row[k]) for k in ("R", "U", "V")))
        maker = Questions(game)
        reply = list(map(int, row["values"].split()))
        _, _, graph = inputs(maker, key, row["known"], reply)
        # Rebuild with the original letters before drawing a new common map.
        cols = [LETTERS.index(a) for a in row["known"]]
        mask = game.compatible(cols, reply)
        hidden = [i for i in range(8) if i not in cols]
        raw = maker.graph(key, mask, hidden)
        assert solve(raw)[1] == solve(graph)[1]
        order = sorted(LETTERS, key=lambda a: digest("second-map-1", key, a))
        labels = dict(zip(LETTERS, order, strict=True))
        raw["root"] = dict(sorted((labels[a], opt) for a, opt in raw["root"].items()))
        truth = {labels[a]: int(row["cost_" + a]) for a in LETTERS if row["cost_" + a]}
        assert truth == {labels[LETTERS[i]]: game.choice(mask, i) for i in hidden}
        simple = reduce_graph(raw)
        versions = {}
        for arm in ARMS:
            base = simple if arm.startswith("pruned") else raw
            drawn = display(base, key, arm.endswith("ordered"))
            assert solve(drawn)[0] == truth
            versions[arm] = drawn
        yield row, labels, versions
        maker.node.cache_clear()


def prepare():
    requests, maps = {}, {}
    stats = {a: Counter() for a in ARMS}
    for row, labels, versions in cases():
        key = row["id"]
        assert key not in maps
        maps[key] = labels
        for arm, graph in versions.items():
            text = graph_prompt(graph)
            assert key not in text and "optimal" not in text
            requests[key, arm] = text
            stats[arm].update(nodes=len(graph["nodes"]),
                              choices=sum(map(len, graph["nodes"].values())), chars=len(text))
    assert len(maps) == 72 and len(requests) == 288 and len(set(requests.values())) == 281
    assert stats["full"]["nodes"] == stats["ordered"]["nodes"] == 1958
    assert stats["pruned"]["nodes"] == stats["pruned_ordered"]["nodes"] == 1092
    assert stats["full"]["choices"] == stats["ordered"]["choices"] == 5431
    assert stats["pruned"]["choices"] == stats["pruned_ordered"]["choices"] == 2411
    assert [stats[arm]["chars"] for arm in ARMS] == [66102, 61349, 39429, 37327]
    for arm, summary in stats.items():
        print(arm, dict(summary))
    print("prompts", len(requests), "unique texts", len(set(requests.values())))
    print("manifest", manifest(requests))
    assert manifest(requests) == MANIFEST
    return maps, requests


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prompts", type=Path, help="write a new JSONL file of synthetic prompts")
    args = parser.parse_args()
    _, requests = prepare()
    if args.prompts:
        with args.prompts.open("x", encoding="utf8") as stream:
            for (key, arm), text in sorted(requests.items()):
                print(json.dumps(dict(id=key, arm=arm, prompt=text), ensure_ascii=False), file=stream)
    print("PASS")
