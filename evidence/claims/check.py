"""Offline checks of claim links, selected facts and small examples. Python 3.10+."""
import argparse
import csv
import json
import re
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path, PurePosixPath

HERE = Path(__file__).resolve().parent
TRACKS = dict(T="tourism", Q="method", D="disclosure", F="fairness")
FIELDS = {"title", "claim", "known", "scope", "next", "falsifier"}
# Anchors only. Run the repository's Lean checks to verify the declarations.
LEAN = {
    "T3": {"Certificates.lean": ["certifies_iff"]},
    "Q1": {"WorstCase.lean": ["optimal"]},
    "Q2": {"RankBound.lean": ["rank_optima"], "RankSharp.lean": ["best_rank_constant"],
           "CompactSharp.lean": ["compact_rank_constant","compact_five_decision","compact_five"],
           "CompactSmall.lean": ["best_two_peak_constant_all","compact_threshold"]},
    "Q3": {"BatchBound.lean": ["two_batch_optima"],
           "BatchSharp.lean": ["sharp_two_batches", "best_two_batch_constant"]},
    "D1": {"Disclosure.lean": ["published_bounds", "unchanged"]},
    "D2": {"Disclosure.lean": ["five_bounds", "six_bounds", "five_max", "six_max"]},
    "D3": {"Minimum.lean": ["minimum_changes", "minimum_levels"]},
    "F1": {"FairDraft.lean": ["even", "odd"]},
    "F2": {"FairDraft.lean": ["classification", "no_two_rounds", "six_distinct"]},
}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def unique_pairs(pairs):
    result = dict(pairs)
    require(len(result) == len(pairs), "Duplicate JSON key")
    return result


def read(path):
    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique_pairs)


def indexed(path):
    rows = read(path)
    result = {row["id"]: row for row in rows}
    require(len(result) == len(rows), f"Duplicate ID in {path.name}")
    return result


def repo_file(root, name):
    parts = PurePosixPath(name).parts
    require(parts and not ({"..", "/", "."} & set(parts))
            and re.fullmatch(r"[A-Za-z0-9_./-]+", name), f"Bad path {name}")
    # Allow --root testing before copying this directory to evidence/claims.
    local = parts[:2] == ("evidence", "claims")
    base = HERE if local else root
    path = base.joinpath(*(parts[2:] if local else parts)).resolve()
    require(path.is_relative_to(base) and path.is_file(), f"Missing or unsafe path {name}")
    return path


def strings(values):
    return (isinstance(values, list) and bool(values)
            and all(isinstance(v, str) and v.strip() for v in values)
            and len(set(values)) == len(values))


def validate(root):
    notes = indexed(root / "evidence/review.json")
    extras = indexed(HERE / "references.json")
    claims = indexed(HERE / "claims.json")
    require(not (notes.keys() & extras.keys()), "Overlapping source IDs")
    require(set(extras) == {"X01", "X02", "X03", "X04", "X05", "X06"}, "Supplement references")
    refs = notes | extras
    require(set(claims) == {p + str(i) for p in TRACKS for i in (1, 2, 3)}, "Claim IDs")
    cited = set()
    for key, row in claims.items():
        require(row["track"] == TRACKS[key[0]], key + " track")
        require(row["kind"] in {"empirical", "theory", "synthetic"}, key + " kind")
        expected = "lean" if key in LEAN else ("reproduction" if key == "T1" else "argument")
        require(row["level"] == expected, key + " evidence level")
        require(row["issue"] == {"T1": 1, "Q2": 2, "F2": 3, "D1": 4}.get(key), key + " issue")
        for lang, pattern in (("zh", r"[\u4e00-\u9fff]"), ("en", "[A-Za-z]")):
            values = row[lang]
            require(set(values) == FIELDS and all(isinstance(v, str) and re.search(pattern, v)
                    for v in values.values()), key + " " + lang)
        require(strings(row["sources"]) and strings(row["paths"]), key + " links")
        files = [repo_file(root, name) for name in row["paths"]]
        for source in row["sources"]:
            require(source in refs, key + " unknown source " + source)
            cited.add(source)
            ref = refs[source]
            require(ref["title"].strip() and ref["locator"].strip()
                    and ref["url"].startswith("https://") and type(ref["year"]) is int, source)
            if source in extras:
                require(ref["level"] == "passage" and ref["path"] in row["paths"]
                        and ref["url"] in repo_file(root, ref["path"]).read_text(encoding="utf-8"),
                        key + " supplemental reference " + source)
            else:
                require(ref["level"] in {"full", "abstract"}, source + " unknown reading depth")
                if ref["level"] == "abstract":
                    require("摘要" in row["zh"]["known"] and "abstract" in row["en"]["known"].lower(),
                            key + " flag abstract-only source")
        for name, declarations in LEAN.get(key, {}).items():
            bodies = [f.read_text(encoding="utf-8") for f in files if f.name == name]
            for declaration in declarations:
                require(len(bodies) == 1 and re.search(r"(?m)^theorem " + declaration + r"\b", bodies[0]),
                        f"{key} missing anchor {name} {declaration}")
    require(extras.keys() <= cited, "Unreferenced supplement")
    print(f"Links: {len(claims)} claims, {len(cited & notes.keys())} reading notes, "
          f"{len(extras)} supplemental passages. Lean names checked only.")


def peak(row):
    return sum(sorted(row)[-2:])


def screen(root):
    """Build eligible pairs directly from the frozen monthly rows."""
    folder = root / "tourism"
    series = {}
    with (folder / "eu27.csv").open(encoding="utf-8", newline="") as src:
        for r in csv.DictReader(src):
            if len(r["geo"]) != 4 or r["flags"]:
                continue
            nums = [r[f"M{i:02}"] for i in range(1, 13)]
            if not all(nums) or not r["TOTAL"]:
                continue
            months = list(map(int, nums))
            if min(months) >= 0 and sum(months) == int(r["TOTAL"]) > 0:
                series[r["geo"], int(r["year"]), r["residence"]] = months
    valid = {}
    for geo, year, tag in series:
        if tag != "TOTAL":
            continue
        rows = [series.get((geo, year, group)) for group in ("TOTAL", "DOM", "FOR")]
        if all(rows) and all(x == y + z for x, y, z in zip(*rows)):
            valid[geo, year] = rows
    pairs = [k for k in valid if (k[0], k[1] + 1) in valid and 2020 <= k[1] < 2025]
    require(len(pairs) == 1136, "T1 pair count")
    cases = {"top2": set(), "adjacent2": set()}
    for geo, year in pairs:
        for rule, hits in cases.items():
            def share(x):
                value = peak(x) if rule == "top2" else max(a + b for a, b in zip(x, x[1:]))
                return Fraction(value, sum(x))
            changes = [share(b) - share(a) for a, b in zip(valid[geo, year], valid[geo, year+1])]
            if changes[0] < 0 < min(changes[1:]):
                hits.add((geo, year))
                if rule == "top2":
                    require(min(map(abs, changes)) <= Fraction(1, 2000), "T1 threshold")
    a, b = cases.values()
    require((len(a), len(b), len(a & b)) == (5, 3, 0), "T1 reversal counts")
    with (folder / "sensitivity/reversals.csv").open(encoding="utf-8", newline="") as src:
        reported = list(csv.DictReader(src))
    for rule, hits in cases.items():
        require(hits == {(r["geo"], int(r["start"])) for r in reported if r["rule"] == rule},
                "T1 case IDs " + rule)
    snapshot = read(folder / "saarland.json")
    for year in (2024, 2025):
        require(valid["DEC0", year] == snapshot[f"published_{year}"], "DEC0 transcription")
    print("T1: 1,136 pairs. Top two 5, adjacent 3, overlap 0.")
    return snapshot


def subsets(items):
    for n in range(len(items) + 1):
        yield from combinations(items, n)


def saarland(snapshot):
    _, *before = snapshot["published_2024"]
    totals, *after = snapshot["published_2025"]
    caps = [peak(a) * sum(b) // sum(a) for a, b in zip(before, after)]
    require(caps == [443043, 137871], "T3 caps")
    months = set(range(12))
    summer = {5, 6, 7}
    require(all(peak([row[j] for j in summer]) > cap for row, cap in zip(after, caps)),
            "T3 summer witnesses")
    # Precompute feasible edits by moving mass from a peak month to a nonpeak month.
    # A failed row suffices. Its complement absorbs the inverse move.
    edits = set()
    for row, cap in zip(after, caps):
        for i, j in product(months, repeat=2):
            if i == j:
                continue
            moved = row.copy()
            excess = peak(row) - cap
            moved[i] -= excess
            moved[j] += excess
            if peak(moved) <= cap and all(0 <= x <= c for x, c in zip(moved, totals)):
                edits.add(frozenset([i, j]))
    accepted = []
    for observed in subsets(months):
        hidden = months - set(observed)
        yes = summer.isdisjoint(hidden) or len(hidden) <= 1
        require(yes != any(pair <= hidden for pair in edits), f"T3 subset {observed}")
        if yes:
            accepted.append(set(observed))
    minimal = [s for s in accepted if not any(t < s for t in accepted)]
    require(len(accepted) == 515 and sorted(map(len, minimal)) == [3, 11, 11, 11], "T3 counts")
    count = 0
    for first in months:
        for j, k in combinations(months - {first}, 2):
            if {first, j} == {6, 7}:
                j, k = k, j
            for bit in (0, 1):
                foreign = [39115] * 12
                foreign[first], foreign[j], foreign[k] = 69000, 68871 + bit, 39113 - bit
                domestic = [t - f for t, f in zip(totals, foreign)]
                require(sum(foreign) == sum(after[1]) and min(domestic) >= 0
                        and peak(domestic) > caps[0] and peak(foreign) == caps[1] + bit,
                        f"Q1 completions {first}, {j}, {k}")
            count += 1
    require(count == 660, "Q1 hidden pairs")
    print("T3: 515 of 4,096 sets, four inclusion-minimal. Q1: 660 pairs of completions.")


def five(root):
    """Minimize the worst cost by trying every informative first batch recursively."""
    fixture = read(root / "tourism/adaptivity/five.json")
    c = (4, 3, 3, 2, 1)
    require(fixture == dict(c=list(c), R=5, u=4, v=5, h=2), "Q3 inputs")
    rows = tuple(x for x in product(*(range(t+1) for t in c)) if sum(x) == 5)
    labels = {x: peak(x) > 4 and peak([t-a for t, a in zip(c, x)]) > 5 for x in rows}

    @cache
    def cost(pool, rounds):
        if len({labels[x] for x in pool}) == 1:
            return 0
        if rounds == 0:
            return 100
        best = 100
        for batch in subsets(range(len(c))):
            if not batch or len(batch) >= best:
                continue
            groups = defaultdict(list)
            for x in pool:
                groups[tuple(x[i] for i in batch)].append(x)
            if len(groups) > 1:
                best = min(best, len(batch) + max(cost(tuple(g), rounds-1) for g in groups.values()))
        return best

    require(len(rows) == 66 and sum(labels.values()) == 7, "Q3 tables")
    require([cost(rows, r) for r in (1, 2, 5)] == [4, 4, 3], "Q3 optimal costs")
    print("Q3: 66 synthetic tables, fixed 4, two batches 4, sequential 3.")


def sales(root):
    data = read(root / "disclosure/apple.json")
    reports = [data["annual"][str(y)] for y in (2024, 2025)]
    bounds = []
    for r in reports:
        R, C, N = r["products"][0], r["segments"][2], r["total"]
        require(sum(r["products"]) == sum(r["segments"]) == N, "D1 totals")
        bounds.append((max(0, R+C-N), min(R, C)))
    require((bounds[1][0]-bounds[0][1], bounds[1][1]-bounds[0][0]) == (-66952, 64377),
            "D1 bounds")
    for scenario, expected in [("tables_only", (-66952, 64377)),
                               ("premium_2_to_5", (-4084, -146)), ("premium_2_to_6", (-4754, 498))]:
        claim = data["claims"][scenario]
        for key, value in zip(("lower", "upper"), expected):
            a, b = [data["synthetic_tables"][t] for t in claim[key]]
            for table, r in zip((a, b), reports):
                require(min(map(min, table)) >= 0 and list(map(sum, table)) == r["products"]
                        and list(map(sum, zip(*table))) == r["segments"], "D1/D2 margins")
            require(b[0][2] - a[0][2] == value, "D1/D2 endpoint")
    print("D1/D2: annual cell bounds and endpoint table margins. Full model in disclosure/verify.py.")


def bonus():
    """For a single observer fix their ranking. Branch over all other sincere picks."""
    order = "ABCCAB"

    def visit(observer, turn, available, bundles):
        if turn == len(order):
            mine = sum(bundles[observer])
            for agent, scores in bundles.items():
                if agent != observer:
                    require(sum(scores) - min(scores) <= mine, "F3 original order fails")
            return
        owner = order[turn]
        choices = [max(available)] if owner == observer else available
        for score in choices:
            bundles[owner].append(score)
            visit(observer, turn+1, available - {score}, bundles)
            bundles[owner].pop()

    for observer in "ABC":
        visit(observer, 0, set(range(1, 7)), {agent: [] for agent in "ABC"})
    # Under identical rankings write each score as (constant, coefficient of delta).
    def value(turn):
        return 6-turn, int(turn == 0)

    def total(turns):
        return tuple(map(sum, zip(*(value(t) for t in turns))))

    require(order[4] == "A" and total([i for i, a in enumerate(order) if a == "B"]) == (6, 0)
            and total([i for i, a in enumerate(order) if a == "A" and i != 4]) == (6, 1),
            "F3 common ranking or deletion")
    # Count the bonus groups within the original Borda classification only.
    groups = Counter()
    for a, b in product(permutations("ABC"), repeat=2):
        if all(a.index(i) + 3 + b.index(i) <= 6 for i in a):
            p, q = a.index("B"), 3 + b.index("B")
            groups[6 - p - q if p else None] += 1
    require(groups == {None: 8, 0: 8, 1: 6, 2: 2}, "F3 original orders by bonus")
    print("F3: ABCCAB compares 6 with 6 + delta. Bonus groups (unlimited, 0, 1, 2): 8, 8, 6, 2.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=HERE.parents[1], help="Repository root")
    root = parser.parse_args().root.resolve()
    validate(root)
    saarland(screen(root))
    five(root)
    sales(root)
    bonus()


if __name__ == "__main__":
    main()
