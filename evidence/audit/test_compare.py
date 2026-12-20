"""Test the independent offline worksheet reader with fabricated decisions."""
from copy import deepcopy
from compare import blank, compare, edition, validate, TRACKS


def main():
    deck, key = edition()
    for t in TRACKS:
        obj = blank(deck, t)
        assert compare(obj) == {"track": t, "completed": 0, "required": 25}
        assert "label" not in deck["tracks"][t][0]
        for row in obj["rows"]:
            row.update(label=key["labels"][row["id"]]["label"], note="dummy")
        assert compare(obj)["disagreements"] == []
        obj["rows"][3]["label"] = "direct" if obj["rows"][3]["label"] != "direct" else "unclear"
        assert [r["id"] for r in compare(obj)["disagreements"]] == [obj["rows"][3]["id"]]
        obj["rows"][0]["note"] = "\u2002\ufeff\u2029\ufeff \u3000"
        assert validate(obj, deck) == 24
        obj["rows"][0]["note"] = "\u0085"
        assert validate(obj, deck) == 25
        obj["rows"][0]["note"] = "dummy"
        obj["revealed"] = True
        for change in ({"snapshot": "x"}, {"rows": []}, {"track": "unknown"},
                       {"revealed": 1}, {"current": True}, {"current": 25}, {"actor": "somebody"}):
            try:
                validate({**obj, **change}, deck)
            except ValueError:
                continue
            raise AssertionError(change)
        for change in ({"id": "W1"}, {"label": ""}, {"note": "  "}, {"note": "\x00"},
                       {"note": "🚂"*241}, {"note": "\ud800"}, {"note": None}, {"label": {}}):
            bad = deepcopy(obj)
            bad["rows"][1].update(change)
            try:
                validate(bad, deck)
            except ValueError:
                continue
            raise AssertionError(change)
    print("4 tracks, blind exports, completed comparisons and malformed inputs checked.")


if __name__ == "__main__":
    main()
