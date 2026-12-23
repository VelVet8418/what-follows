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


def check(name):
    lines = subprocess.check_output(
        [sys.executable, "-B", HERE / (name + ".py")], text=True
    ).splitlines()
    assert lines.pop() == "exceptions 0", name
    counts = [literal_eval(line[line.index("{") :]) for line in lines]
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


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("Use a positive worker count.")
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for name, lines in pool.map(check, CHECKS):
            print(name, *lines, sep="\n", flush=True)
    print("PASS", len(CHECKS), "programs")


if __name__ == "__main__":
    main()
