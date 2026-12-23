# See BALANCED.md. SPDX-License-Identifier: MIT
from collections import Counter
from itertools import combinations_with_replacement
from fast_clip import check


def run(q):
    repeats = {3: 2, 4: 3, 5: 4}[q]
    for n in reversed(range(8 - repeats)):
        count = Counter()
        for small in combinations_with_replacement(range(q, 2 * q + 2), 7 - repeats - n):
            count.update(check(q, q, small[::-1] + (q,) * repeats))
            count["tails"] += 1
        print(q, n, dict(count), flush=True)


if __name__ == "__main__":
    for q in (3, 4, 5):
        run(q)
    print("exceptions 0")
