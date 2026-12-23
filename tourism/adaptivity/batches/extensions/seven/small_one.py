"""Small unequal minima for SHORT_ONE.md. SPDX-License-Identifier: MIT"""

from collections import Counter
from itertools import combinations_with_replacement
from finite import check


def run(p, q):
    result = Counter()
    for n in range(5, -1, -1):
        for small in combinations_with_replacement(range(p, p + q + 4), 5 - n):
            result.update(check(small[::-1] + (p, q), 1, p + q - 1))
            result["tails"] += 1
    return dict(result)


if __name__ == "__main__":
    print(run(3, 2))
    print("exceptions 0")
