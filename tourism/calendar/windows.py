"""Offline comparison of twelve common starting months. Python 3.10+."""
import argparse
from collections import Counter, defaultdict
import csv
from dataclasses import dataclass
from hashlib import sha256
import io
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
DIGEST = "e87aac0a85436e2e1eaee8b8c7f0843c30cbc882a399df4b1bd6ac0c31627712"
GROUPS = ("TOTAL", "DOM", "FOR")
RULES = ("top2", "adjacent2")
YEARS = range(2020, 2026)
EXAMPLES = ("AT33", "DEC0")
REVERSAL = (-1, 1, 1)


def source(path):
    data = path.read_bytes().replace(b"\r\n", b"\n")
    if sha256(data).hexdigest() != DIGEST:
        raise ValueError("Expected the frozen eu27.csv (LF or CRLF)")
    rows = defaultdict(dict)
    reader = csv.reader(io.StringIO(data.decode("utf-8")))
    next(reader)  # Header is covered by the file digest.
    for geo, _, year, group, annual, *months, flags in reader:
        if len(geo) == 4:
            rows[geo, int(year)][group] = annual, months, flags
    return rows


def validate(rows):
    if not all(g in rows for g in GROUPS):
        return "missing_row"
    if any(flags for _, _, flags in rows.values()):
        return "flagged"
    if any(not a or not all(m) for a, m, _ in rows.values()):
        return "missing_value"
    series = []
    for group in GROUPS:
        annual, months, _ = rows[group]
        counts = tuple(map(int, months))
        if len(counts) != 12 or min(counts) < 0 or sum(counts) <= 0:
            return "invalid_count"
        if sum(counts) != int(annual):
            return "annual_gap"
        series.append(counts)
    if any(t != d + f for t, d, f in zip(*series)):
        return "monthly_gap"
    return series


@dataclass(frozen=True)
class Peak:
    first: int
    second: int
    nights: int
    denominator: int


def peak(values, rule):
    if rule == "top2":
        i, j = sorted(sorted(range(12), key=values.__getitem__, reverse=True)[:2])
    else:
        # Only the fixed-calendar diagnostic permits a last-to-first pair.
        pairs = range(12 if rule == "ring" else 11)
        i = max(pairs, key=lambda k: values[k] + values[(k + 1) % 12])
        j = (i + 1) % 12
    return Peak(i, j, values[i] + values[j], sum(values))


def change(a, b):
    return b.nights * a.denominator - a.nights * b.denominator


def signs(pairs):
    differences = [change(a, b) for a, b in pairs]
    return tuple((d > 0) - (d < 0) for d in differences)


def month(index):
    return f"{index // 12}-{index % 12 + 1:02}"


def detail(geo, start, rule, pairs):
    for group, (a, b) in zip(GROUPS, pairs):
        row = [geo, rule, group]
        for offset, p in ((start, a), (start + 12, b)):
            row.extend([month(offset), month(offset + p.first), month(offset + p.second),
                        p.nights, p.denominator])
        d = change(a, b)
        yield row + [(d > 0) - (d < 0), f"{100 * d / (a.denominator * b.denominator):.8f}"]


def stats(records, jan):
    rev = {key for key, s in records.items() if s == REVERSAL}
    return dict(n=len(records), declines=sum(s[0] < 0 for s in records.values()),
                reversals=len(rev), retained=sum(jan[k] == REVERSAL for k in rev),
                same_total=sum(s[0] == jan[k][0] for k, s in records.items()),
                same_dom=sum(s[1] == jan[k][1] for k, s in records.items()),
                same_for=sum(s[2] == jan[k][2] for k, s in records.items()),
                same_all=sum(s == jan[k] for k, s in records.items()))


def summarize(starts):
    jan = starts[0]
    counts = Counter(sum(row[k] == REVERSAL for row in starts) for k in jan)
    return dict(
        all_starts_same={
            label: sum(all(row[k][i] == s[i] for row in starts) for k, s in jan.items())
            for i, label in enumerate(GROUPS)
        } | {"joint": sum(all(row[k] == s for row in starts) for k, s in jan.items())},
        reversals_any=len(jan) - counts[0],
        reversals_every=counts[12],
        reversal_start_counts=dict(sorted(counts.items())),
        reversal_months={
            f"{g} {y}": [m for m, row in enumerate(starts, 1) if row[g, y] == REVERSAL]
            for g, y in sorted(jan) if any(row[g, y] == REVERSAL for row in starts)
        },
    )


def analyze(path, examples=EXAMPLES):
    raw = source(path)
    codes = sorted({g for g, _ in raw})
    series, bad = {}, {}
    for g in codes:
        for y in YEARS:
            result = validate(raw[g, y])
            if isinstance(result, str):
                bad[g, y] = result
            else:
                series[g, y] = result

    base = {r: {} for r in (*RULES, "ring")}
    details = [["geo", "rule", "group", *[f"{side}_{col}" for side in ("a", "b")
                for col in ("start", "month1", "month2", "peak", "total")], "sign", "delta_pp"]]
    for g, y in sorted(series):
        if (g, y + 1) not in series:
            continue
        for rule in base:
            pairs = [(peak(a, rule), peak(b, rule))
                     for a, b in zip(series[g, y], series[g, y + 1])]
            base[rule][g, y] = signs(pairs)
            if g in examples and rule != "ring":
                details.extend(detail(g, 12 * y, rule, pairs))

    # Position 0 is January of y. Position 12 is January of y+1.
    # For each y the same 11 interior comparisons serve both alignments.
    shifted = {r: [dict() for _ in range(13)] for r in RULES}
    empty = set()
    slots = base["top2"]
    for g, y in slots:
        if (g, y + 1) not in slots:
            continue
        joined = [a + b + c for a, b, c in zip(*(series[g, y + i] for i in range(3)))]
        if any(sum(x[k:k+12]) <= 0 for x in joined for k in range(25)):
            empty.add((g, y))
            continue
        for rule, positions in shifted.items():
            positions[0][g, y] = base[rule][g, y]
            positions[12][g, y] = base[rule][g, y + 1]
            for k in range(1, 12):
                pairs = [(peak(x[k:k+12], rule), peak(x[k+12:k+24], rule)) for x in joined]
                positions[k][g, y] = signs(pairs)
                if g in examples:
                    details.extend(detail(g, y * 12 + k, rule, pairs))

    report = dict(codes=len(codes), slots=len(codes) * (len(YEARS) - 1), eligible=len(slots))
    table = [["alignment", "rule", "start_month", *stats({}, {})]]
    for rule in base:
        reference = base["adjacent2" if rule == "ring" else rule]
        table.append(["full", rule, 1, *stats(base[rule], reference).values()])
    for anchor, offset in (("start", 0), ("end", 1)):
        excluded = Counter()
        for g, y in slots:
            third = y + 2 if anchor == "start" else y - 1
            if third not in YEARS:
                excluded["endpoint"] += 1
            elif (g, third) in bad:
                excluded[bad[g, third]] += 1
            elif (g, y - offset) in empty:
                excluded["zero_window"] += 1
        support = shifted["top2"][0]
        if len(slots) - sum(excluded.values()) != len(support):
            raise ValueError("Coverage mismatch")
        section = report[anchor] = dict(excluded=dict(excluded), aligned=len(support),
                                        codes=len({g for g, _ in support}))
        for rule, positions in shifted.items():
            rows = [positions[12 * offset], *positions[1:12]]
            starts = [{(g, y + offset): s for (g, y), s in row.items()} for row in rows]
            section[rule] = summarize(starts)
            for m, row in enumerate(starts, 1):
                table.append([anchor, rule, m, *stats(row, starts[0]).values()])
    details[1:] = sorted(details[1:], key=lambda r: (r[0], r[3], r[1], GROUPS.index(r[2])))
    return report, table, details


def encode(rows):
    stream = io.StringIO()
    csv.writer(stream, lineterminator="\n").writerows(rows)
    return stream.getvalue()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--csv", type=Path, default=HERE.parent / "eu27.csv")
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--check", action="store_true", help="compare with the published files")
    action.add_argument("--write", type=Path, help="create a new directory with the results")
    action.add_argument("--show", metavar="CODE", help="print window pairs for a region as CSV")
    args = parser.parse_args()
    report, table, details = analyze(args.csv, (args.show,) if args.show else EXAMPLES)
    results = {"coverage.json": json.dumps(report, indent=2) + "\n",
               "summary.csv": encode(table), "examples.csv": encode(details)}
    if args.check:
        for name, text in results.items():
            if (HERE / name).read_text(encoding="utf-8") != text:
                raise SystemExit(f"Mismatch in {name}")
        print("Verified coverage.json, summary.csv and examples.csv.")
    elif args.write:
        args.write.mkdir()
        for name, text in results.items():
            (args.write / name).write_text(text, encoding="utf-8", newline="\n")
    elif args.show:
        if len(details) == 1:
            raise SystemExit("No eligible comparisons for this code.")
        print(results["examples.csv"], end="")
    else:
        print(results["summary.csv"], end="")


if __name__ == "__main__":
    main()
