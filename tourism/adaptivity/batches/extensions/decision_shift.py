"""Relabel identical decision graphs with the root order held fixed.

Python 3.10+, standard library, offline. See SHIFT.md.
SPDX-License-Identifier: MIT
"""
import argparse
from collections import Counter
import json
from pathlib import Path

from decision_bank import Game, LETTERS, load
from decision_graphs import display, reduce_graph
from decision_panel import Questions, digest, graph_prompt, holdout, manifest, panel, solve

ARMS = ("full_a", "full_b", "compact_a", "compact_b")
MANIFEST = "9e5b0dce4abfd32a459498422e578e3daeef4c93c8fa09c43789108be0e75e15"


def ledgers():
    """The 217 eligible rows in the two eight-column searches through 6 and 8."""
    used = {r["capacities"] for r in load("decision-holdout.csv")}
    rows = [r for r in load("round-witnesses.csv")
            if r["m"] == "8" and int(r["capacities"].split()[0]) <= 8
            and (int(r["capacities"].split()[0]) <= 6 or r["D"] == r["rounds"] == "6")
            and r["capacities"] not in used and int(r["passing"]) <= 3000
            and int(r["feasible"]) <= 60000]
    assert len(rows) == 217
    return sorted(rows, key=lambda r: digest(r["capacities"], r["R"], r["U"], r["V"],
                                             "deep-sources"))


def numbers(row):
    c = tuple(map(int, row["capacities"].split()))
    return c, *(int(row[k]) for k in ("R", "U", "V"))


def rebuild():
    previous = {sig for f in (panel, holdout) for _, _, _, sig, _ in f()}
    assert len(previous) == 113
    reduced = set()
    for entry in ledgers():
        c, r, u, v = numbers(entry)
        game = Game(c, r, u, v)
        assert len(game.good) == int(entry["passing"])
        assert game.full.bit_count() == int(entry["feasible"])
        maker = Questions(game)
        quota = Counter()
        for cols, reply, group, costs in game.cases((1, 2)):
            value = min(costs.values())
            if value < 4 or quota[value] >= 6 or list(costs.values()).count(value) != 1:
                continue
            key = digest(c, r, u, v, cols, reply, "shift-v1")[:16]
            graph = maker.graph(key, group, [i for i in range(8) if i not in cols])
            if not 16 <= len(graph["nodes"]) <= 420:
                continue
            exact, signature = solve(graph)
            assert exact == costs
            if signature in previous:
                continue
            other, second = solve(reduce_graph(graph))
            assert other == costs
            if second in reduced or len(graph_prompt(graph)) > 14500:
                continue
            previous.add(signature)
            reduced.add(second)
            quota[value] += 1
            row = game.describe(cols, reply, group, costs)
            yield {name: str(x) for name, x in dict(id=key, **row).items()}
        game.value.cache_clear()
        maker.node.cache_clear()


def label_maps(key):
    first = sorted(LETTERS, key=lambda a: digest("shift-label-a", key, a))
    # Rotate all displayed letters by a nonzero offset. A question never
    # retains its name between the two presentations.
    offset = 1 + int(digest("shift-label-b", key), 16) % 7
    second = [LETTERS[(LETTERS.index(a) + offset) % 8] for a in first]
    return {tag: dict(zip(LETTERS, names, strict=True))
            for tag, names in (("a", first), ("b", second))}


def cases():
    for row in load("decision-shift.csv"):
        key = row["id"]
        c, r, u, v = numbers(row)
        cols = tuple(LETTERS.index(a) for a in row["known"])
        reply = tuple(map(int, row["values"].split()))
        assert key == digest(c, r, u, v, cols, reply, "shift-v1")[:16]
        game = Game(c, r, u, v)
        group = game.compatible(cols, reply)
        assert game.mixed(group)
        hidden = [i for i in range(8) if i not in cols]
        truth = {LETTERS[i]: game.choice(group, i) for i in hidden}
        assert None not in truth.values()
        exact = game.describe(cols, reply, group, truth)
        assert row == {k: str(x) for k, x in dict(id=key, **exact).items()}
        assert len(row["optimal"]) == 1 and 4 <= int(row["depth"]) <= 5
        maker = Questions(game)
        graph = maker.graph(key, group, hidden)
        compact = reduce_graph(graph)
        maps = label_maps(key)
        order = sorted(truth, key=lambda a: digest("shift-order", key, a))
        versions = {}
        for kind, raw in (("full", graph), ("compact", compact)):
            drawn = display(raw, key, kind == "compact")
            for tag, labels in maps.items():
                renamed = {labels[a]: drawn["root"][a] for a in order}
                shown = dict(root=renamed, nodes=drawn["nodes"])
                costs, sig = solve(shown)
                assert costs == {labels[a]: v for a, v in truth.items()}
                versions[kind + "_" + tag] = (shown, sig)
        yield row, maps, versions
        maker.node.cache_clear()
        game.value.cache_clear()


def prepare():
    prompts, mappings = {}, {}
    scores = Counter()
    shapes = {arm: set() for arm in ARMS}
    for row, maps, versions in cases():
        key = row["id"]
        for arm in ARMS:
            graph, sig = versions[arm]
            prompts[key, arm] = graph_prompt(graph)
            mappings[key, arm] = maps[arm[-1]]
            shapes[arm].add(sig)
            scores[arm] += len(graph["nodes"])
    assert len(prompts) == len(set(prompts.values())) == 320
    assert all(len(s) == 80 for s in shapes.values())
    assert scores == dict(full_a=3919, full_b=3919, compact_a=2331, compact_b=2331)
    for kind in ("full", "compact"):
        assert shapes[kind + "_a"] == shapes[kind + "_b"]
    print("nodes", dict(scores), "prompts", len(prompts), "manifest", manifest(prompts))
    assert manifest(prompts) == MANIFEST
    return mappings, prompts


def main():
    if not __debug__:
        raise SystemExit("Use Python without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rebuild", action="store_true", help="Repeat candidate selection.")
    parser.add_argument("--prompts", type=Path, help="Write synthetic questions to a new file.")
    args = parser.parse_args()
    rows = load("decision-shift.csv")
    assert len(rows) == len({row["id"] for row in rows}) == 80
    assert len(set(map(numbers, rows))) == 50 and len({row["capacities"] for row in rows}) == 33
    assert Counter(int(row["depth"]) for row in rows) == {4: 65, 5: 15}
    if args.rebuild:
        assert rows == sorted(rebuild(), key=lambda r: r["id"])
        print("Selection replayed")
    _, prompts = prepare()
    if args.prompts:
        with args.prompts.open("x", encoding="utf8") as stream:
            for (key, arm), text in sorted(prompts.items()):
                print(json.dumps(dict(id=key, arm=arm, prompt=text), ensure_ascii=False), file=stream)
    print("PASS")


if __name__ == "__main__":
    main()
