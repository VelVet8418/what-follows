"""Create the frozen EU27 subset of Eurostat's tourism cube. Standard library only."""
import argparse
import csv
import hashlib
import itertools
import json
from pathlib import Path
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
URL = "https://ec.europa.eu/eurostat/api/dissemination/statistics/1.0/data/tour_occ_nin2m?lang=EN&unit=NR"
EU = set("BE BG CZ DK DE EE IE EL ES FR HR IT CY LV LT LU HU MT NL AT PL PT RO SI SK FI SE".split())
MONTHS = ["TOTAL"] + [f"M{m:02d}" for m in range(1, 13)]
YEARS = list(map(str, range(2020, 2026)))
GROUPS = ["TOTAL", "DOM", "FOR"]


def project(data):
    """JSON-stat arrays vary with dimension order. Keep status and missing values."""
    dims = data["id"]
    index = {key: data["dimension"][key]["category"]["index"] for key in dims}
    match = {"freq": "A", "nace_r2": "I551-I553", "unit": "NR"}
    if set(dims) != set(match) | {"geo", "time", "month", "c_resid"}:
        raise ValueError(f"Unknown cube dimensions {dims}")
    if data["extension"]["id"] != "TOUR_OCC_NIN2M":
        raise ValueError("Unexpected dataset")
    geo = sorted(g for g in index["geo"] if g[:2] in EU and 2 <= len(g) <= 5)
    flags = data.get("status", {})
    labels = data["dimension"]["geo"]["category"]["label"]
    values = data["value"]
    if not isinstance(flags, dict) or not isinstance(values, dict):
        raise ValueError("Expected sparse Eurostat JSON-stat format")
    for g, y, res in itertools.product(geo, YEARS, GROUPS):
        vals, statuses = [], []
        for m in MONTHS:
            ref = dict(match, geo=g, time=y, c_resid=res, month=m)
            ix = 0
            for dim, size in zip(dims, data["size"], strict=True):
                ix = ix * size + index[dim][ref[dim]]
            v = values.get(str(ix))
            if v is not None and (type(v) is not int or v < 0):
                raise ValueError(f"Bad count {g} {y} {m} {v}")
            vals.append(v)
            statuses.append(flags.get(str(ix), ""))
        if any(v is not None for v in vals) or any(statuses):
            yield [g, labels[g], y, res, *vals, "|".join(f"{k}={v}" for k, v in zip(MONTHS, statuses) if v)]


def export(blob, dest):
    data = json.loads(blob)
    with dest.open("x", newline="", encoding="utf-8") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(["geo", "label", "year", "residence", *MONTHS, "flags"])
        out.writerows(project(data))
    print("Updated", data["updated"])
    print("Input SHA256 ", hashlib.sha256(blob).hexdigest())
    print("Output SHA256", hashlib.sha256(dest.read_bytes()).hexdigest())


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description="Write a NEW comparison file. The live source may be revised.")
    cli.add_argument("destination", type=Path)
    cli.add_argument("--json", type=Path, help="Optional file downloaded earlier from the same URL")
    args = cli.parse_args()
    if args.json:
        raw = args.json.read_bytes()
    else:
        with urlopen(URL, timeout=90) as response:
            raw = response.read()
    export(raw, args.destination)
