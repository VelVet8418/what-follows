"""Reproduce the synthetic nine-column example. Python 3.10+, standard library.

Run from any directory. No network, data files or solver installation required.
SPDX-License-Identifier: MIT
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

import check_partitions as partitions
from search_two import try_batches

sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "notes" / "sharp"))
from check_sharp import measure, split


CAP = (6, 5, 5, 3, 3, 2, 2, 1, 1)
NAMES = "ABCDEFGHI"


def sequential(x):
    """The proposed tree. x need only implement indexed reads."""
    a = x[0]
    if a == 0:
        b, c = x[1], x[2]
        if b + c == 9:
            f, g = x[5], x[6]
            return b + c + f == 11 or b + c + g == 11
        d, e = x[3], x[4]
        return (b + d + e == 11 or c + d + e == 11
                or (b + c == 10 and d + e == 0))
    d, e, f, g = x[3], x[4], x[5], x[6]
    return 11 - a in (d + e, d + f, d + g, e + f, e + g)


class Reads:
    def __init__(self, row):
        self.row = row
        self.path = ""

    def __getitem__(self, i):
        self.path += NAMES[i]
        return self.row[i]


def adversary(passed, failed):
    """One first reply per set, allowed to use a different pair for each triple."""
    columns = range(9)
    negative = set(failed)
    changes = {}
    for x in passed:
        pairs = set()
        for i in columns:
            for j in columns:
                if i != j and x[i] > 0 and x[j] < CAP[j]:
                    y = list(x)
                    y[i] -= 1
                    y[j] += 1
                    if tuple(y) in negative:
                        pairs.add(frozenset((i, j)))
        changes[x] = pairs
    count = 0
    for size in range(7):
        for first in combinations(columns, size):
            groups = {}
            for x, pairs in changes.items():
                reply = tuple(x[i] for i in first)
                groups.setdefault(reply, set()).update(pairs)
            hidden = set(columns).difference(first)
            triples = list(combinations(hidden, 3))
            assert any(all(any(pair.issubset(h) for pair in pairs) for h in triples)
                       for pairs in groups.values()), first
            count += 1
    return count


def main():
    if not __debug__:
        raise RuntimeError("Checks require assertions")
    passed, failed = split(CAP, 11, 3, 3, 11, 12)
    assert (len(passed), len(passed) + len(failed)) == (17, 11234)
    supports = {"".join(k for k, v in zip(NAMES, x) if v) for x in passed}
    assert supports == set("BCF BCG BCH BCI BDE CDE ADE ADF ADG AEF AEG".split())
    paths = Counter()
    for label, rows in ((True, passed), (False, failed)):
        for x in rows:
            reads = Reads(x)
            assert sequential(reads) == label, x
            paths[reads.path] += 1
    assert set(paths) == {"ABCFG", "ABCDE", "ADEFG"}
    print("17 of 11234 pass. Five-query paths", dict(paths))

    costs, totals, _, conflict = measure(CAP, passed, failed)
    assert costs == (3, 5, 7, 7, 7)
    assert Counter(totals.values()) == {7: 207, 8: 304, 9: 1}
    assert [s for s in conflict if s.bit_count() == 7 and not conflict[s]] == [127]
    print("Cmax D B2 F P", costs, "First-set costs", dict(Counter(totals.values())))

    data = partitions.tables(CAP, only=11)[11]
    mask = 1 << (10 * sum(CAP[:3]) + 11)
    for group, label in ((passed, True), (failed, False)):
        assert [tuple(x) for x, bits in data if bool(bits & mask) == label] == group
    assert (11, 11, 12, 7, 5) in partitions.candidates(CAP, 11, data)
    assert [partitions.strategy(CAP, data, 11, 12, b) for b in (5, 6, 7)] == [
        "gap", "gap", "fixed"]
    assert try_batches(CAP, 11, 11, 12, 6) is None
    assert try_batches(CAP, 11, 11, 12, 7) == ()
    assert adversary(passed, failed) == 466
    print("Projection, reply partitions and transfers agree. All 466 first sets defeated.")


if __name__ == "__main__":
    main()
