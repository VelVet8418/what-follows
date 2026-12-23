"""Generate and audit the finite evidence for the strict eight-column ledger.

The output is checked by Lean. Python 3.10+, standard library.
SPDX-License-Identifier: MIT
"""

from pathlib import Path
from itertools import combinations
from collections import defaultdict
from functools import cache
from check_rounds import Replay, accepts, tables, ways
import argparse

C = (12, 9, 9, 7, 4, 2, 2, 1)
R, U, V = 17, 16, 24
IDX = tuple(range(8))


def subsets(lo, hi):
    for size in range(lo, hi + 1):
        yield from combinations(IDX, size)


def strategy(g):
    plans = {}

    @cache
    def build(rows, free, r, depth):
        if not g.mixed(rows, free, r):
            return ".stop true" if rows else ".stop false"
        assert depth > 0
        choices = []
        for k in free:
            if g.works(rows, free, r, depth, depth, (k,)):
                groups = g.split(rows, free, r, (k,))
                choices.append((len(groups), sum(t.bit_count() for _, t, _ in groups), k))
        _, _, i = min(choices)
        rest = tuple(k for k in free if k != i)
        children = [
            build(rows & g.by[i].get(a, 0), rest, r - a, depth - 1)
            for a in range(min(C[i], r) + 1)
        ]
        while children and children[-1] == ".stop false":
            children.pop()
        assert children
        node = (i, tuple(children))
        if node not in plans:
            plans[node] = "p" + str(1 + len(plans))
        return plans[node]

    root = build(g.all, IDX, R, 5)
    print(
        "roots",
        g.roots(5),
        "nodes",
        len(plans),
        "root",
        root,
        "mixed and resolved states",
        build.cache_info().misses,
    )
    return root, plans


def adversary(rows):
    """A small set of passing rows suffices to defeat every first list."""
    pairs = list(subsets(2, 2))
    edges = []
    for x in rows:
        here = set()
        for pair in pairs:
            for i, j in (pair, pair[::-1]):
                if x[i] and x[j] < C[j]:
                    y = list(x)
                    y[i] -= 1
                    y[j] += 1
                    if not accepts(C, y, U, V):
                        here.add(pair)
        edges.append(here)
    requirements = []
    for q in subsets(0, 6):
        groups = defaultdict(list)
        for k, x in enumerate(rows):
            groups[tuple(x[i] for i in q)].append(k)
        target = list(combinations([i for i in IDX if i not in q], 2))
        good = []
        for members in groups.values():
            needed = []
            for pair in target:
                avail = sum(1 << k for k in members if pair in edges[k])
                if not avail:
                    break
                needed.append(avail)
            else:
                good.append(tuple(needed))
        assert good
        requirements.append(sorted(good, key=lambda sets: -sum(x.bit_count() for x in sets)))
    assert len(requirements) == 247
    requirements.sort(key=len)

    def covers(active):
        return all(
            any(all(x & active for x in option) for option in group) for group in requirements
        )

    active = (1 << len(rows)) - 1
    for k in sorted(range(len(rows)), key=lambda k: (len(edges[k]), rows[k])):
        less = active ^ (1 << k)
        if covers(less):
            active = less
    sample = [row for j, row in enumerate(rows) if active & (1 << j)]
    assert len(sample) == 27 and covers(active)
    print("first sets", len(requirements), "passing rows for replies", len(sample))
    return sample


def hard_row(g):
    queries = list(subsets(3, 3))
    for x in g.rows:
        for q in queries:
            group = g.all
            for i in q:
                group &= g.by[i][x[i]]
            if group.bit_count() == ways(
                tuple(C[i] for i in IDX if i not in q), R - sum(x[i] for i in q)
            ):
                break
        else:
            label = True
            others = (y for y in tables(C, R) if not accepts(C, y, U, V))
            break
    else:
        for x in tables(C, R):
            if accepts(C, x, U, V):
                continue
            for q in queries:
                group = g.all
                for i in q:
                    group &= g.by[i].get(x[i], 0)
                if not group:
                    break
            else:
                label = False
                others = g.rows
                break
        else:
            raise AssertionError
    cover = {}
    for y in others:
        eq = {i for i in IDX if x[i] == y[i]}
        if len(eq) >= 3:
            cover.setdefault(frozenset(eq), y)
    remaining = set(subsets(0, 3))
    chosen = []
    while remaining:
        best = max(cover, key=lambda s: sum(s.issuperset(q) for q in remaining))
        assert any(best.issuperset(q) for q in remaining)
        remaining = {q for q in remaining if not best.issuperset(q)}
        chosen.append(cover.pop(best))
    print("hard", x, label, "opposite rows", len(chosen))
    return x, label, chosen


def encode(x):
    return sum(a << (5 * i) for i, a in enumerate(x))


def make():
    g = Replay(C, R, U, V)
    assert len(g.rows) == 305 and g.total == 38452
    assert g.win(5, 5) and not g.win(6, 2) and g.win(7, 1)
    root, plans = strategy(g)
    sample = adversary(g.rows)
    x, label, opposite = hard_row(g)
    out = [
        "import RoundUpper",
        "",
        "/-!",
        "# A five-question strategy with both thresholds below the row totals",
        "",
        "Generated with strict_material.py. Lean recomputes terminal labels and checks",
        "all feasible replies, including unlisted branches with a default negative leaf.",
        "-/",
        "namespace Transfers.Rounds.StrictEight",
        "set_option maxRecDepth 4096",
        "set_option maxHeartbeats 20000000",
        "",
        "def game : Game 8 := ⟨(fun i => [12, 9, 9, 7, 4, 2, 2, 1][i.val]?.getD 0), 17, 16, 24⟩",
        "",
    ]
    for (i, children), name in plans.items():
        out.append(f"private def {name} : Plan 8 := .ask {i} [{', '.join(children)}]")
    out.extend(
        [
            "",
            "theorem upper : Seq (Feasible game.c game.R) game.f 5 :=",
            f"  game.verify_ok (by decide) {root} (by decide +kernel)",
            "",
            "def replies : List Nat :=",
            "  [" + ",\n   ".join(map(lambda v: str(encode(v)), sample)) + "]",
            "",
            "def challenge : Nat := " + str(encode(x)),
            "def truth : Bool := " + str(label).lower(),
            "def counters : List Nat :=",
            "  [" + ",\n   ".join(map(lambda v: str(encode(v)), opposite)) + "]",
            "",
            "#print axioms upper",
            "end Transfers.Rounds.StrictEight",
            "",
        ]
    )
    g.clear()
    return "\n".join(out)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--export", type=Path)
    args = ap.parse_args()
    text = make()
    if args.export:
        with args.export.open("x", encoding="utf8", newline="\n") as f:
            f.write(text)
    else:
        path = Path(__file__).resolve().parent / "formal" / "StrictEightPlan.lean"
        assert text == path.read_text(encoding="utf8")
    print("PASS")
