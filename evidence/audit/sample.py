"""Offline v1 title audit. No fetching, file writes, or automatic relevance decisions."""
import argparse
from collections import Counter
from contextlib import redirect_stdout
import csv
import hashlib
import io
import json
from pathlib import Path
import re
import runpy
import sys

HERE = Path(__file__).resolve().parent
TRACKS = ("tourism", "fairness", "disclosure", "method")
LABELS = ("direct", "unclear", "mismatch")
PREFIX = "what-follows/title-audit/v1/"
N = 25


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read_csv(name):
    with (HERE / name).open(encoding="utf-8-sig", newline="") as f:
        return list(csv.DictReader(f))


def rank(work):
    return hashlib.sha256((PREFIX + work["id"]).encode("utf-8")).digest(), work["id"]


def draw(works, scan):
    require(all(len(w["track"]) == 1 and w["track"][0] in TRACKS for w in works),
            "Expected exactly one v1 track per ID")
    for track in TRACKS:
        group = sorted((w for w in works if w["track"] == [track]), key=rank)
        require(len(group) >= N, f"Too few records for {track}")
        for i, w in enumerate(group[:N], 1):
            hit = re.search(scan["ROUTES"][track], scan["normalized"](w["title"]))
            require(hit, w["id"])
            yield dict(track=track, rank=str(i), id=w["id"], type=w["type"],
                       title=w["title"], route_match=hit.group())


def check_labels(sample):
    decisions = read_csv("decisions.csv")
    require(len(decisions) == len(sample), "Wrong number of decisions")
    counts = {t: dict.fromkeys(LABELS, 0) for t in TRACKS}
    for target, row in zip(sample, decisions):
        require(all(row[k] == v for k, v in target.items()), f"Sample changed at {target['id']}")
        label = row["label"]
        require(label in LABELS and row["note"].strip(), f"Missing decision at {target['id']}")
        counts[target["track"]][label] += 1
    return counts


def crosswalk(review, works, normalize):
    """Require identical normalized titles. A matched arXiv base ID ignores versions."""
    require(len(review) == len({r["id"] for r in review}) == 20, "Expected 20 review IDs")
    require(Counter(r["track"] for r in review) == Counter(dict.fromkeys(TRACKS, 5)),
            "Changed review mix")
    results = {}
    for r in review:
        require(r["level"] in ("full", "abstract") and r["locator"].strip(), r["id"])
        url = r["url"].casefold()
        arxiv = re.fullmatch(r"https://arxiv\.org/(?:html|pdf)/(.+?)v\d+(?:\.pdf)?", url)
        key = "10.48550/arxiv." + arxiv[1] if arxiv else url.removeprefix("https://doi.org/")
        matches = {}
        for w in works:
            if normalize(w["title"]) == normalize(r["title"]):
                same = key == w["doi"].casefold()
                matches[w["id"]] = ("arXiv base" if arxiv else "DOI") if same else "title only"
        if matches:
            results[r["id"]] = matches
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence", type=Path, default=HERE.parent)
    parser.add_argument("--pages", type=Path, help="Optional local raw v1 pages, named NN_PP.json")
    parser.add_argument("--draw", action="store_true", help="Emit a blank CSV to stdout")
    args = parser.parse_args()
    folder = args.evidence.resolve()
    scan = runpy.run_path(str(folder / "scan.py"))
    with redirect_stdout(io.StringIO()):
        scan["audit"](folder)

    def load(name):
        return json.loads((folder / (name + ".json")).read_bytes())

    works, excluded, manifest = map(load, ("works", "excluded", "queries"))
    sample = list(draw(works, scan))
    if args.draw:
        writer = csv.DictWriter(sys.stdout, fieldnames=[*sample[0], "label", "note"], lineterminator="\n")
        writer.writeheader()
        writer.writerows(sample)
        return

    normalize = scan["normalized"]
    titles = Counter(normalize(w["title"]) for w in works)
    doi = [w["doi"].casefold() for w in works if w["doi"]]
    review = load("review")
    examples = read_csv("exclusions.csv")
    reasons = {w["id"]: w["why"] for w in excluded}
    for row in examples:
        require(reasons.get(row["id"]) == row["why"], f"Exclusion changed at {row['id']}")
    report = dict(
        indexed=len(works), by_track=Counter(w["track"][0] for w in works),
        types=Counter(w["type"] for w in works), distinct_titles=len(titles),
        repeated_title_groups=sum(n > 1 for n in titles.values()),
        missing_doi=len(works) - len(doi), distinct_doi=len(set(doi)),
        retracted_flags=sum(w["retracted"] is True for w in works),
        sample_counts=check_labels(sample), levels=Counter(r["level"] for r in review),
        matching_titles=crosswalk(review, works, normalize),
        raw_pages="not supplied; exclusion example titles not checked against raw pages",
    )
    if args.pages:
        rows, log = scan["read_pages"](args.pages)
        require(log == manifest, "Page hashes or query manifest differ")
        kept, dropped = [], []
        for w in rows:
            reason = scan["screen"](w)
            if reason == "index":
                kept.append(scan["annotate"](w))
            else:
                dropped.append(dict(id=w["id"], query=w["query"], why=reason))
        require(kept == works and dropped == excluded, "Screening replay differs")
        raw_titles = {w["id"]: w["title"] for w in rows}
        for row in examples:
            require(raw_titles[row["id"]] == row["title"], row["id"])
        report["raw_pages"] = sum(len(q["sha256"]) for q in log)
    print(json.dumps(report, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", newline="\n")
    main()
