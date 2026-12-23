"""Rebuild the seven-column finite implications and compare their coverage.

Run with Python 3.12 from any directory. No external packages or data.
SPDX-License-Identifier: MIT
"""

import argparse
from ast import literal_eval
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
# Match named stages even if the print order changes.
CHECKS = {
    "short_one": {"input": 3916, "valid": 337, "special": 10, "states": 81},
    "small_one": {"tails": 462, "rows": 70920, "easy": 389, "plan": 16606, "split": 14174},
    "last_unit": {"input": 10067, "valid": 346, "special": 2},
    "short_two": {"asked": 171, "hidden": 57, "replacement": 3, "uniform": 3,
                  "suffix patterns": 11, "interior": 3},
    "one_slack": {"input": 10067, "valid": 365, "special": 2},
    "three": {"asked": 171, "hidden": 57, "marker fourth": 4, "increases": 17,
              "Y fourth": 4, "replacement": 3},
    "unit_bound": {"probes": 7684, "canonical": 8110, "center": 16, "top": 10},
    "unit_short": {"possible roots": [3, 4, 5], "ordinary families": 3},
    "unit_pair": {"possible roots": [3, 4, 5], "small leaf configurations": 44},
    "short": {"plans": 2332, "expand": 212, "all": 3318, "need": 824,
              "roots": 10, "endpoints": 7},
    "finite": [
        {"tails": 2871, "rows": 978736, "easy": 2656, "plan": 34169, "split": 17840},
        {"tails": 2464, "rows": 1593083, "easy": 2276, "plan": 50233, "split": 33431},
    ],
    "crossvalid": {"sampled tails": 15},
    "one": {"ordered": 4560, "preliminary": 5218, "potential": 128, "labels": 291, "rooted": 14},
    "two": {"ordered": 4560, "preliminary": 5218, "potential": 901,
            "labels": 8823, "rooted": 4, "final": 3},
    "edge": {"families": 1376, "preliminary": 933, "orientations": 23630, "plans": 1738},
    "large": {"families": 1376, "preliminary": 933, "orientations": 23630, "plans": 1738},
    "small": {"charge and margin cases": 93},
    "boundary_low": {"possible roots": [3, 4, 5], "small leaf configurations": 44},
    "upper": {
        "families": 1376,
        "preliminary": 933,
        "orientations": 23630,
        "root cases": 10,
        "roots": 20,
    },
    "asymmetric": {"ordered": 2321, "potential": 107, "root": 234},
    "asymmetric_mix": [36, 66, 6],
    "three_mix": [54, 9, 6, 7],
    "three_clip": [
        {"easy": 1, "tails": 1},
        {"easy": 6, "tails": 6},
        {"rows": 279395, "split": 145, "plan": 86, "tails": 21},
    ],
    "dynamic": {
        "nonempty families": 1376,
        "six-position probe": 479,
        "expanded families": 104,
        "patterns": 9568,
        "residual patterns": 3470,
        "order-compatible patterns": 364,
        "loose choices": 3522,
        "tie checks": 32,
    },
    "lowtotal": {"ideals": 352, "easy": 7, "one hard": 12},
    "balanced": {"ordered": 1979, "potential": 406, "loose": 185, "root": 192},
    "balanced_mix": {"asked": 7863, "hidden": 1751, "asked larger": 4, "hidden larger": 2},
    "majority": {
        "patterns": 207296,
        "order-compatible patterns": 15352,
        "residual": 38,
        "root checks": 94,
        "additional plans": 88,
    },
    "unbalanced": {
        "patterns": 207296,
        "order-compatible patterns": 15352,
        "residual": 371,
        "loose choices": 3557,
        "roots": 692,
        "final plans": 46,
    },
    "endpoint": [
        {
            "patterns": 207834,
            "order-compatible patterns": 15698,
            "residual": 478,
            "loose choices": 4370,
            "final plans": 179,
        },
        {
            "patterns": 208051,
            "order-compatible patterns": 15817,
            "residual": 443,
            "choices": 1315,
            "shifted probes": 43,
        },
    ],
    "endpoint_two": [260, 736, 891, 617, 466, 6930],
    "canonical": {"preliminary": 933, "surviving orientations": 1852, "order needed": 118},
    "spread": {
        "patterns": 9568,
        "residual patterns": 3470,
        "order-compatible patterns": 364,
        "loose choices": 3522,
        "tie checks": 32,
    },
    "equal_min": {"patterns": 207296, "order compatible": 15352, "preliminary": 1764, "rooted": 382},
    "equal_small": [
        160,
        320,
        480,
        512,
        96,
        960,
        780,
        2136,
        3366,
        3198,
        1280,
        17640,
        720,
        1440,
        1872,
        796,
        240,
        4320,
    ],
}

# For each small minimum q, check every number of large positions n, in
# decreasing order. Record both the number of tails and the coded row count.
SMALL = {
    "fast_small": {
        3: [(1, 3800), (5, 13692), (15, 21414), (35, 23692), (70, 24378), (126, 544338)],
        4: [(1, 6920), (6, 20130), (21, 29966), (56, 45484), (126, 1777544)],
        5: [(1, 4290), (7, 10434), (28, 25750), (84, 3224196)],
    },
    "balanced_tiny": {
        1: [(1, 280), (5, 1364), (15, 3684), (35, 11210), (70, 19570), (126, 29610)],
        2: [(1, 700), (6, 3564), (21, 8454), (56, 78226), (126, 169018), (252, 317230)],
    },
    "balanced_three": {3: [(1, 440), (7, 40126), (28, 151196), (49, 255426)]},
}


def check(name):
    lines = subprocess.check_output(
        [sys.executable, "-B", HERE / (name + ".py")], text=True
    ).splitlines()
    assert lines.pop() == "exceptions 0", name
    if name in ("asymmetric_mix", "three_mix"):
        assert len(lines) == 1
        assert literal_eval(lines[0][lines[0].index("[") :]) == CHECKS[name]
        return name, lines
    if name == "three_clip":
        assert [int(line.split()[0]) for line in lines] == [2, 1, 0]
    counts = [literal_eval(line[line.index("{") :]) for line in lines]
    if name in SMALL:
        wanted = [(q, n, *counts)
                  for q, table in SMALL[name].items()
                  for n, counts in zip(reversed(range(len(table))), table)]
        actual = [(*map(int, line.split()[:2]), item["tails"], item["rows"])
                  for line, item in zip(lines, counts, strict=True)]
        assert actual == wanted, (name, actual)
        return name, lines
    expected = CHECKS[name]
    if name == "equal_small":
        assert [tuple(map(int, row.split()[:3])) for row in lines] == [
            (q, p, n) for q, p in [(1, 2), (2, 3), (2, 4)] for n in reversed(range(6))
        ]
        assert [item["rows"] for item in counts] == expected
    elif name == "endpoint_two":
        assert [int(row.split()[0]) for row in lines] == [5, 4, 3, 2, 1, 0]
        assert [item["rows"] for item in counts] == expected
    else:
        expected = expected if isinstance(expected, list) else [expected]
        assert len(expected) == len(counts)
        for target, row in zip(expected, counts):
            assert target.items() <= row.items(), (name, row)
    return name, lines


REGRESSION = {
    "short_one_sample": [
        {"rows": 196454, "large marker": 41506, "above": 1464, "moves": 1241634}
    ],
    "row_transfers": [
        {"rows": 81165, "moves": 439896, "shared": 984},
        {"rows": 197593, "moves": 1465985, "shared": 1021},
    ],
    "numeric": [{"pass": 537918, "XX": 537918, "YY": 537918, "mixed": 1075836}],
    "charged": [{"pass": 149110, "XX": 148943, "YY": 149110, "mixed": 298220}],
}


def regression(name):
    lines = subprocess.check_output(
        [sys.executable, "-B", HERE / (name + ".py")], text=True
    ).splitlines()
    assert [literal_eval(line[line.index("{"):]) for line in lines] == REGRESSION[name]
    return name, lines


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--regression", action="store_true",
                        help="Run only the supplementary sample checks.")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("Use a positive worker count.")
    names = list(REGRESSION) if args.regression else [*SMALL, *CHECKS]
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for name, lines in pool.map(regression if args.regression else check, names):
            print(name, *lines, sep="\n", flush=True)
    print("PASS", len(names), "programs")


if __name__ == "__main__":
    main()
