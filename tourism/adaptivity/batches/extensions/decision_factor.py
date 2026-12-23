"""One capacity vector per case, two letter maps, two graph transformations.

Reconstruct every label and graph from the public residual ledger.
Python 3.10+, standard library. SPDX-License-Identifier: MIT
"""

import argparse
from collections import Counter, defaultdict
from functools import cache
import json
from pathlib import Path

from check_rounds import accepts, tables, ways
from decision_bank import Game, LETTERS, load
from decision_graphs import display, reduce_graph
from decision_panel import Questions, digest, graph_prompt, manifest, solve
from decision_shift import label_maps, numbers

KINDS = ("full", "ordered", "pruned", "compact")
ARMS = tuple(f"{kind}_{suffix}" for kind in KINDS for suffix in "ab")
MANIFEST = "25e58d3fef83c5144ac4abb7efc9cc03af2acb7a907ee1557106a91cec3ecb28"


class Conditional(Game):
    """Enumerate only the rows compatible with the fixed replies."""

    def __init__(self, c, r, u, v, cols, reply):
        assert len(c) == 8 and tuple(sorted(c, reverse=True)) == c and min(c) > 0
        assert len(cols) == len(reply) and 1 <= len(cols) <= 4
        assert tuple(sorted(set(cols))) == cols and all(0 <= k < 8 for k in cols)
        assert all(0 <= a <= c[i] for i, a in zip(cols, reply))
        self.c, self.r, self.u, self.v = c, r, u, v
        self.hidden = [k for k in range(8) if k not in cols]
        self.cells = [defaultdict(int) for _ in c]
        self.good = []
        self.yes = self.no = 0
        template = dict(zip(cols, reply))
        remaining = tuple(c[i] for i in self.hidden)
        residual = r - sum(reply)
        for j, tail in enumerate(tables(remaining, residual)):
            template.update(zip(self.hidden, tail))
            x = tuple(template[i] for i in range(8))
            flag = 1 << j
            for i, a in enumerate(x):
                self.cells[i][a] |= flag
            if accepts(c, x, u, v):
                self.yes |= flag
                self.good.append(x)
            else:
                self.no |= flag
        self.full = self.yes | self.no
        assert self.full.bit_count() == ways(remaining, residual)
        self.value = cache(self._value)


def material(c, r, u, v, cols, reply):
    key = digest(c, r, u, v, cols, reply, "factor-v1")[:16]
    game = Conditional(c, r, u, v, cols, reply)
    maker = Questions(game)
    try:
        assert game.mixed(game.full)
        truth = {LETTERS[k]: game.choice(game.full, k) for k in game.hidden}
        assert None not in truth.values()
        row = game.describe(cols, reply, game.full, truth)
        graph = maker.graph(key, game.full, game.hidden)
        pruned = reduce_graph(graph)
        full_costs, first = solve(graph)
        reduced_costs, second = solve(pruned)
        assert full_costs == reduced_costs == truth
        return {k: str(a) for k, a in dict(id=key, **row).items()}, graph, pruned, first, second
    finally:
        maker.node.cache_clear()
        game.value.cache_clear()


def versions(key, graph, pruned):
    maps = label_maps(key)
    root = sorted(graph["root"], key=lambda a: digest("factor-order", key, a))
    truth = solve(graph)[0]
    views = {}
    for kind in KINDS:
        base = pruned if kind in ("pruned", "compact") else graph
        drawn = display(base, key, kind in ("ordered", "compact"))
        for suffix, labels in maps.items():
            renamed = {labels[a]: drawn["root"][a] for a in root}
            shown = dict(root=renamed, nodes=drawn["nodes"])
            costs, _ = solve(shown)
            assert costs == {labels[a]: truth[a] for a in root}
            views[f"{kind}_{suffix}"] = graph_prompt(shown)
    return maps, views


def cases():
    for row in load("decision-factor.csv"):
        c, r, u, v = numbers(row)
        cols = tuple(LETTERS.index(a) for a in row["known"])
        reply = tuple(map(int, row["values"].split()))
        exact, graph, pruned, first, second = material(c, r, u, v, cols, reply)
        assert exact == row
        maps, texts = versions(row["id"], graph, pruned)
        yield row, maps, texts, first, second, (len(graph["nodes"]), len(pruned["nodes"]))


def prepare():
    stats = Counter()
    maps, prompts = {}, {}
    previous = {
        r["capacities"]
        for f in ("decisions.csv", "decision-holdout.csv", "decision-shift.csv")
        for r in load(f)
    }
    seen, hidden, signatures = set(), set(), set()
    for row, labels, texts, first, second, counts in cases():
        key = row["id"]
        c = row["capacities"]
        unread = tuple(w for a, w in zip(LETTERS, c.split()) if a not in row["known"])
        assert c not in previous and c not in seen and unread not in hidden
        assert first not in signatures and second not in signatures and first != second
        assert len(row["optimal"]) == 1 and int(row["depth"]) == len(unread) - 2
        assert len(set(texts.values())) == 8
        seen.add(c)
        hidden.add(unread)
        signatures.update([first, second])
        stats[int(row["depth"])] += 1
        stats["full_nodes"] += counts[0]
        stats["pruned_nodes"] += counts[1]
        for a in ARMS:
            assert (key, a) not in prompts
            prompts[key, a] = texts[a]
            maps[key, a] = labels[a[-1]]
    assert len(seen) == len(hidden) == 128
    assert stats[4] == stats[5] == 64
    assert len(prompts) == len(set(prompts.values())) == 1024
    print("cases, graph nodes", dict(stats), "manifest", manifest(prompts), flush=True)
    assert manifest(prompts) == MANIFEST
    assert stats["full_nodes"] == 8750 and stats["pruned_nodes"] == 5250
    return maps, prompts


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prompts", type=Path, help="Write the 1,024 prompts to a new file.")
    args = parser.parse_args()
    _, prompts = prepare()
    if args.prompts:
        with args.prompts.open("x", encoding="utf8") as stream:
            for (key, arm), text in sorted(prompts.items()):
                print(
                    json.dumps(dict(id=key, arm=arm, prompt=text), ensure_ascii=False),
                    file=stream,
                )
    print("PASS")
