# See FINITE.md. SPDX-License-Identifier: MIT
from finite import jobs, patterns, test
import balanced_tiny as base

tested = 0
for i, (q, L, n, t) in enumerate(jobs()):
    if i not in [0, 1, 11, 45, 131, 271, 792, 800, 901, 1500, 1584, 1590, 1610, 1791, 2100]:
        continue
    K = 2 * q - L
    a = {(u, v, r): h for u, v, r, h in base.patterns(t, L, K) if u + v <= n}
    b = {(u, v, r): h for u, v, r, h in patterns(t, L, K) if u + v <= n}
    assert a == b
    c = (2 * q + 4,) * n + t
    for h in a.values():
        assert test(h, c[:-1], q) == base.test(h, c[:-1], q)
    tested += 1
assert tested == 15
print({"sampled tails": tested})
print("exceptions 0")
