"""Count completions for the exact-total family, including its short endpoint.

All cases are synthetic. Run with Python 3.10+ and the standard library.
SPDX-License-Identifier: MIT
"""
import argparse
from collections import Counter
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "gap"))
from count_transcripts import costs, positives

sys.path.insert(0, str(HERE.parents[3] / "notes" / "sharp"))
from check_sharp import measure, split


def check(a, e, q, t):
    assert 1 <= a <= min(e, q) and t >= 1
    c = (7,) * a + (6,) + (3,) * e + (2,) * q + (1,) * t
    k, v = a + e, 7 * a + 3 * e - 1
    result = costs(c, k, 8, v, first_rank=2)
    total, yes, depth, batch, fixed, prefix = result
    assert yes == q + 2 * e + a * (2 * q + t)
    assert depth == q + 1 + e and fixed == prefix == q + 1 + k
    expected = depth if e == t == 1 else min(fixed, max(depth, q + 1 + a + t))
    assert batch == expected, (c, result)

    # Cross-check the smaller examples without any restriction on support.
    if len(c) <= 9:
        passed, failed = split(c, 8, 2, k, 8, v)
        assert set(passed) == set(positives(c, k, 8, v, first_rank=2))
        assert len(passed) + len(failed) == total
        observed, _, _, _ = measure(c, passed, failed)
        assert observed[1:] == result[2:]
    if (a, e, q, t) == (2, 2, 2, 2):
        assert result == (4684, 18, 5, 7, 7, 7)
        print("Nine columns, ranks 2 and 4. Rows, passing, D, B2, F, P", result)
    return batch - depth


def main():
    if not __debug__:
        raise RuntimeError("Checks require assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--smoke', action='store_true', help='one unequal-rank regression')
    if parser.parse_args().smoke:
        assert check(2, 2, 2, 2) == 2
        return
    losses = Counter()
    for k in range(2, 9):
        for a in range(1, k // 2 + 1):
            e = k - a
            for q in (a, a + 1):
                for t in sorted({1, max(1, e - a), max(1, e - 1), e, k}):
                    losses[check(a, e, q, t)] += 1
    assert set(losses) == set(range(5))
    print(sum(losses.values()), "synthetic instances. Counts by B2 - D", dict(sorted(losses.items())))


if __name__ == "__main__":
    main()
