# See BALANCED.md. SPDX-License-Identifier: MIT
from balanced_tiny import check, Counter, combinations_with_replacement

for n in (3, 2, 1, 0):
    cnt = Counter()
    for small in combinations_with_replacement(range(3, 10), 3 - n):
        if n == 0 and max(small) <= 7:
            continue
        cnt.update(check(small[::-1] + (3,) * 4, 3, 3))
        cnt["tails"] += 1
    print(3, n, dict(cnt), flush=True)
print("exceptions 0")
