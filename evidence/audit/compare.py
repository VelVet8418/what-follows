"""Validate one offline title review from review.html. Never submit a review."""
import argparse
from collections import Counter
import csv
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
SCHEMA = "what-follows/title-review/v1"
LABELS = ("direct", "unclear", "mismatch")
TRACKS = ("tourism", "fairness", "disclosure", "method")
N = 25
LIMIT = 480
# ECMAScript WhiteSpace and LineTerminator. Python's default also strips
# U+0085, and a second strip cannot handle arbitrarily interleaved U+FEFF.
TRIM = ("\u0009\u000a\u000b\u000c\u000d\u0020\u00a0\u1680"
        "\u2000\u2001\u2002\u2003\u2004\u2005\u2006\u2007\u2008"
        "\u2009\u200a\u2028\u2029\u202f\u205f\u3000\ufeff")


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def edition():
    """Return the public deck and a separate set of project readings."""
    with (HERE / "decisions.csv").open(encoding="utf-8-sig", newline="") as src:
        source = list(csv.DictReader(src))
    translations = json.loads((HERE / "notes.en.json").read_bytes())
    check([row["id"] for row in source] == list(translations), "Translation key mismatch")
    keys = ("id", "title", "type")
    deck = {t: [{k: row[k] for k in keys} for row in source if row["track"] == t] for t in TRACKS}
    check(all(len(cards) == N for cards in deck.values()), "Missing titles")
    baseline = {}
    for r in source:
        check(r["id"] not in baseline, "Duplicate ID")
        note = translations[r["id"]]
        check(r["label"] in LABELS and note.strip() and r["note"].strip(), r["id"])
        baseline[r["id"]] = {"label": r["label"], "zh": r["note"], "en": note,
                             "match": r["route_match"]}
    raw = json.dumps([deck, baseline], ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    fingerprint = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    meta = {"schema": SCHEMA, "snapshot": fingerprint}
    return {**meta, "tracks": deck}, {**meta, "labels": baseline}


def blank(deck, track):
    return {"schema": SCHEMA, "snapshot": deck["snapshot"], "track": track,
            "revealed": False, "current": 0,
            "rows": [{"id": row["id"], "label": "", "note": ""} for row in deck["tracks"][track]]}


def note_ok(note):
    # The browser uses UTF-16 code units for textarea maxlength.
    if not isinstance(note, str):
        return False
    return all((ord(c) >= 32 or c in "\t\n") and not 0xD800 <= ord(c) <= 0xDFFF
               for c in note) and len(note.encode("utf-16-le")) <= 2 * LIMIT


def validate(review, deck):
    check(isinstance(review, dict) and set(review) ==
          {"schema", "snapshot", "track", "revealed", "current", "rows"}, "Invalid review")
    check(review["schema"] == SCHEMA and review["snapshot"] == deck["snapshot"], "Different edition")
    track = review["track"]
    check(track in TRACKS and type(review["revealed"]) is bool, "Invalid track or stage")
    check(type(review["current"]) is int and 0 <= review["current"] < N, "Invalid current card")
    rows = review["rows"]
    check(isinstance(rows, list) and len(rows) == N, "Expected 25 rows")
    count = 0
    for pos, (item, card) in enumerate(zip(rows, deck["tracks"][track]), 1):
        check(isinstance(item, dict) and set(item) == {"id", "label", "note"}
              and item["id"] == card["id"], f"Wrong ID or record at {pos}")
        check(item["label"] in (*LABELS, "") and note_ok(item["note"]), f"Invalid fields at {pos}")
        count += int(bool(item["label"] and item["note"].strip(TRIM)))
    check(count == N or not review["revealed"], "Incomplete comparison")
    return count


def compare(review):
    deck, key = edition()
    completed = validate(review, deck)
    if completed != N:
        return {"track": review["track"], "completed": completed, "required": N}
    differences, pairs = [], Counter()
    for item in review["rows"]:
        project = key["labels"][item["id"]]
        a, b = item["label"], project["label"]
        pairs[a, b] += 1
        if a != b:
            differences.append({"id": item["id"], "review": a, "project": b})
    return {"track": review["track"], "snapshot": deck["snapshot"], "completed": N,
            "revealed_in_file": review["revealed"],
            "rows_by_reviewer_columns_by_project": {a: {b: pairs[a, b] for b in LABELS} for a in LABELS},
            "disagreements": differences}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("file", type=Path, help="One What-Follows-title-*.json export")
    src = p.parse_args().file
    try:
        check(src.stat().st_size <= 131072, "File too large")
        result = compare(json.loads(src.read_text(encoding="utf-8-sig")))
    except (OSError, ValueError, RecursionError) as error:
        sys.exit(f"Review could not be read. {error}")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
