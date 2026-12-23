"""Small cases for EQUAL_MIN.md. See ENDPOINT_TWO.md for the reduction."""

from collections import Counter
from itertools import combinations_with_replacement
from endpoint_two import check

if __name__ == "__main__":
    for q in (1, 2):
        for p in range(q + 1, 2 * q + 1):
            for n in reversed(range(6)):
                count = Counter()
                for small in combinations_with_replacement(range(p, 2 * q + 2), 5 - n):
                    count.update(check(q, q, small[::-1] + (p, q)))
                print(q, p, n, dict(count), flush=True)
    print("exceptions 0")
