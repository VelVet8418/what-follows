"""Independent, standard-library checks for the working paper (Python 3.10+).

Offline by default. --live compares the 78 published counts with Eurostat.
The finite minimax recursion uses labelled rows and no transfer lemmas.
"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, product
import json
from urllib.request import urlopen

SOURCE = ("https://ec.europa.eu/eurostat/api/dissemination/statistics/1.0/data/"
          "tour_occ_nin2m?lang=en&geo=DEC0&time=2024&time=2025&nace_r2=I551-I553&unit=NR")
DOM24 = (101518,108322,143358,148969,189890,190558,196494,222472,180427,178157,124143,113849)
FOR24 = (21786,33052,31228,43643,46157,41612,66267,61992,40608,41755,32852,31182)
DOM25 = (103772,96333,143499,161546,195133,221739,201006,229018,191062,197506,138467,128160)
FOR25 = (21986,41885,28201,43600,48007,42836,76707,72814,42167,40935,35028,34853)


def check(test, *info):
    if not test:
        raise AssertionError(info)


def total_row(x, y):
    return tuple(a + b for a, b in zip(x, y, strict=True))


def complement(c, x):
    return tuple(a - b for a, b in zip(c, x, strict=True))


def peak(x, h=2):
    return sum(sorted(x)[-h:])


def live():
    with urlopen(SOURCE, timeout=30) as r:
        data = json.load(r)
    check(data["extension"]["id"] == "TOUR_OCC_NIN2M")
    for (year, dom, other) in (("2024", DOM24, FOR24), ("2025", DOM25, FOR25)):
        for group, row in (("DOM", dom), ("FOR", other), ("TOTAL", total_row(dom, other))):
            for j, n in enumerate((sum(row), *row)):
                keys = dict(freq="A", unit="NR", geo="DEC0", time=year, nace_r2="I551-I553",
                            c_resid=group, month=f"M{j:02d}" if j else "TOTAL")
                ix = 0
                for d, size in zip(data["id"], data["size"], strict=True):
                    ix = ix * size + data["dimension"][d]["category"]["index"][keys[d]]
                check(data["value"][str(ix)] == n and not data.get("status", {}).get(str(ix)),
                      "Revised or flagged cell", keys, n, data["value"].get(str(ix)))
    print("Live Eurostat extract matches all 78 values. Updated", data["updated"])


def saarland():
    annual = total_row(DOM25, FOR25)
    caps = []
    for a, b in [(DOM24, DOM25), (FOR24, FOR25), (total_row(DOM24, FOR24), annual)]:
        delta = 100 * (Fraction(peak(b), sum(b)) - Fraction(peak(a), sum(a)))
        caps.append(peak(a) * sum(b) // sum(a))
        print("Annual totals, peaks, change in percentage points",
              sum(a), sum(b), peak(a), peak(b), f"{float(delta):+.6f}")
    check(caps[:2] == [443043, 137871] and peak(annual) < caps[2])
    check(min(annual) == 125758 and annual[6] + annual[7] == 579545)
    months = set(range(12))
    sets = Counter()
    for mask in range(1 << 12):
        seen = {i for i in months if (mask >> i) & 1}
        hidden = months - seen
        # Independently test simultaneous certification via all individual
        # integer water-filling minima, including disclosed entries in each peak.
        forced = []
        for row in (DOM25, FOR25):
            fixed = [row[i] for i in seen]
            mass = sum(row) - sum(fixed)
            rest = []
            for n, c in enumerate(sorted(annual[i] for i in hidden)):
                take = min(c, mass // (len(hidden) - n))
                mass -= take
                rest.append(take)
            check(mass == 0)
            forced.append(peak(fixed + rest))
        truth = all(a > b for a, b in zip(forced, caps))
        check(truth == ({5, 6, 7} <= seen or len(seen) >= 11), mask)
        if truth:
            sets[len(seen)] += 1
            continue
        # Validate each available single transfer in the published-answer proof.
        count = 0
        for row, target, amount, pair in [(DOM25, 443043, 7714, {5, 7}),
                                           (FOR25, 137871, 11650, {6, 7})]:
            for i, j in product(hidden & pair, hidden - pair):
                z = list(row)
                z[i] -= amount
                z[j] += amount
                check(sum(z) == sum(row) and peak(z) == target and
                      all(0 <= z[k] <= annual[k] for k in months) and
                      all(row[k] == z[k] for k in seen), mask, i, j)
                count += 1
        check(count > 0, mask)
    check(sum(sets.values()) == 515 and min(sets) == 3 and sets[3] == 1)
    print("Saarland certificates by cardinality", sorted(sets.items()))
    cases = 0
    for i in months:
        for hidden in combinations(months - {i}, 2):
            j, k = hidden
            if {i, j} == {6, 7}:
                j, k = k, j
            for add in (0, 1):
                z = [39115] * 12
                z[i], z[j], z[k] = 69000, 68871 + add, 39113 - add
                x = complement(annual, z)
                check(min(x) >= 0 and sum(z) == sum(FOR25) and sum(x) == sum(DOM25))
                check(peak(z) == 137871 + add and x[6] + x[7] >= 471430)
            cases += 1
    check(cases == 660)
    print("Saarland worst-case transcripts", cases)


def seven_followup(rows):
    """Check both possible omissions, including how to detect the branch."""
    # Section 16. Search normal configurations directly, using only public data.
    c, r, p = (4,3,3,2,2,1,1), 6, 5
    earlier = set(range(p - 1))
    candidates = set()
    for total in (r, sum(c)-r):
        for a in earlier:
            low = max(1, 5 - c[a])
            t = min(c[p - 1] - 1, 5 // 2)
            if t < low:
                continue
            for b1, b2 in combinations(sorted(earlier - {a}), 2):
                j, k = total - 6, c[b1] + c[b2] - 6
                h = sum(min(t, value) for value in c[p:])
                if k >= 0 and 0 <= j <= (p-4)*t + h - 1 + min(k, 2*t):
                    candidates.add((total, a, b1, b2, t, j, k, h))
    check(candidates == {(6, 0, 1, 2, 1, 0, 0, 2)}, candidates)
    for b in (1, 2):
        other = 3 - b
        first = (0, other, 3)
        changes = set()
        graph = defaultdict(set)
        groups = defaultdict(list)
        remaining = tuple(i for i in range(7) if i not in first)
        for x, label in rows.items():
            key = tuple(x[i] for i in first)
            groups[key].append(x)
            for i, j in combinations(remaining, 2):
                z = list(x)
                z[i] += 1
                z[j] -= 1
                if tuple(z) in rows and rows[tuple(z)] != label:
                    graph[key].add((i,j))
            for ell in (5, 6):
                z = list(x)
                z[4] += 1
                z[ell] -= 1
                if tuple(z) in rows and rows[tuple(z)] != label:
                    changes.add(key)
        check(changes == {(4, 0, 0)}, b, changes)
        for key, group in groups.items():
            edges = graph[key]
            if not edges:
                ask = ()
            elif all(b in e for e in edges):
                ask = (b,)
            else:
                check(all(4 in e for e in edges))
                ask = (4,)
            if key == (4,0,0):
                check(ask == (4,) and {(4,5),(4,6)} <= edges, edges)
            if key == (0,3,0):
                check(ask == (b,))
            if key == (4,0,2):
                check(not ask)
            labels = defaultdict(set)
            for x in group:
                labels[tuple(x[i] for i in ask)].add(rows[x])
            check(all(len(label) == 1 for label in labels.values()))
        for x, label in rows.items():
            a, h, g = key = tuple(x[i] for i in first)
            if key in changes:
                decision = x[4] == 2
            else:
                decision = (h == x[b] == 3) or (a == 4 and g == 2)
            check(decision == label, b, x)
    print("Seven months, both omissions checked on", len(rows), "rows")


def three_peak_example(rows):
    """Check the printed three-question tree and the directed hidden edges."""
    for x, label in rows.items():
        a, b, c, g, e = x
        if b == 0:
            decision = (True, g != 1, c == 0, e == 1, True)[a]
        elif b == 1:
            decision = (a == 0, False, True)[g]
        elif b == 2:
            decision = e == 1 or g == 2
        else:
            decision = True
        check(decision == label, x)
    names = "ABCGE"
    witnesses = {"AB": ("02020","02011","02101"), "AG": ("01300","01201","02101"),
                 "AE": ("00310","01120","01120"), "BC": ("20020","20011","30001"),
                 "BG": ("10201","10201","30001"), "BE": ("00310","00220","10120"),
                 "GE": ("03100","01300","01300")}
    tested = {}
    for first, records in witnesses.items():
        hidden = [i for i, name in enumerate(names) if name not in first]
        answers = (0, 2) if first == "AB" else (0, 0)
        for (i, j), record in zip(combinations(hidden, 2), records, strict=True):
            x = tuple(map(int, record))
            z = list(x)
            z[j] -= 1
            z[i] += 1
            check(rows[x] and not rows[tuple(z)], first, i, j, record)
            check(tuple(x[names.index(name)] for name in first) == answers, first, x)
            # Include the exchange of B and C when extending shorter lists.
            for permutation in ((0, 1, 2, 3, 4), (0, 2, 1, 3, 4)):
                s = frozenset(permutation[names.index(l)] for l in first)
                pair = frozenset((permutation[i], permutation[j]))
                xx = tuple(x[k] for k in permutation)
                zz = tuple(z[k] for k in permutation)
                check(rows[xx] and not rows[zz])
                key = tuple(xx[k] for k in sorted(s))
                if s in tested:
                    check(tested[s][0] == key, s, key)
                else:
                    tested[s] = key, set()
                tested[s][1].add(pair)
    for length in range(3):
        for first in combinations(range(5), length):
            unseen = set(range(5)) - set(first)
            for pair in combinations(unseen, 2):
                check(any(set(first) <= s and frozenset(pair) in edges and
                          (length == 2 or all(key[sorted(s).index(k)] == 0 for k in first))
                          for s, (key, edges) in tested.items()), first, pair)
    print("Rank three, tree and 21 printed transfers checked, including symmetric variants")


def finite(c, r, u, v, hx, hy, expected):
    """No branch compression by capacity, no use of the upper bound."""
    rows = defaultdict(list)
    for x in product(*(range(cap + 1) for cap in c)):
        if sum(x) == r:
            label = peak(x, hx) > u and peak(complement(c, x), hy) > v
            rows[label].append(x)
    yes, no = rows[True], rows[False]
    m = len(c)
    if c == (3, 2, 2, 1):
        check(["".join(map(str, row)) for row in yes] ==
              "0021 0120 0201 0210 1020 1200 2001 3000".split())
        edges = {(i + 1, j + 1) for i, j in combinations(range(m), 2)
                 if any(all(x[k] == z[k] for k in range(m) if k not in (i,j))
                        and abs(x[i] - z[i]) == 1 for x, z in product(yes, no))}
        check(edges == {(1, 2), (1, 3), (2, 3), (2, 4), (3, 4)}, edges)
    if (c, r, u, v, hx, hy) == ((4,3,3,2,2,1,1), 6, 5, 5, 2, 2):
        seven_followup({x: label for label, group in rows.items() for x in group})
    if (c, r, u, v, hx, hy) == ((4,3,3,2,1), 4, 3, 7, 3, 3):
        three_peak_example({x: label for label, group in rows.items() for x in group})
    n = len(yes) + len(no)
    root = (1 << n) - 1
    positive = (1 << len(yes)) - 1
    groups = [defaultdict(int) for _ in c]
    for ix, row in enumerate(yes + no):
        for col, value in enumerate(row):
            groups[col][value] |= 1 << ix
    cuts = [list(d.values()) for d in groups]

    def split(state, batch):
        parts = [state]
        for j in batch:
            parts = [z & g for z in parts for g in cuts[j] if z & g]
        return parts

    def mixed(s):
        return bool(s & positive and s & ~positive)

    @cache
    def depth(state):
        if not mixed(state):
            return 0
        children = [split(state, (i,)) for i in range(m)]
        return 1 + min(max(depth(t) for t in family) for family in children if len(family) > 1)

    def fixed_cost(state, free):
        for size in range(len(free) + 1):
            for cols in combinations(free, size):
                if not any(map(mixed, split(state, cols))):
                    return size
        raise AssertionError("All answers should suffice")

    full = tuple(range(m))
    f = fixed_cost(root, full)
    prefix = next(k for k in range(m) if not any(map(mixed, split(root, full[:k]))))
    ambiguous = root
    cert = []
    for size in range(f + 1):
        prev = ambiguous
        for cols in combinations(full, size):
            ambiguous &= sum(s for s in split(root, cols) if mixed(s))
        cert.append((prev ^ ambiguous).bit_count())
        if not ambiguous:
            break
    # On the small inputs, explicitly enumerate both batches.
    b = f
    if m <= 7:
        for size in range(1, f):
            for first in combinations(full, size):
                left = tuple(i for i in full if i not in first)
                extra = max(fixed_cost(state, left) for state in split(root, first))
                b = min(b, size + extra)
    result = (n, len(yes), f, prefix, depth(root), b if m <= 7 else None, len(cert)-1)
    check(result == expected, c, result, expected)
    print("Finite instance", c, "rows / yes / F / P / D / B2 / Cmax", result, "C counts", cert)
    depth.cache_clear()


def numerical_examples():
    old = (3, 2, 1, 0, 0, 0, 0), (3, 2, 1, 2, 2, 0, 0)
    new = (4, 3, 3, 2, 2, 1, 1)
    check(tuple(map(peak, old)) == (5, 5) and tuple(map(sum, old)) == (6, 10))
    check(sum(new) == 16 and peak(new) == 7 and peak(total_row(*old)) == 10)
    # Section 8.2. Roles (i,j,g) rotate, while both row sums stay fixed.
    x, y = zip((6,0),(5,1),(5,0),(1,4),(0,5),(1,5),(2,4),(1,4),(2,1),(1,4))
    c = total_row(x, y)
    check(min(c[:8]) >= max(c[8:]))
    for z, level in ((x, 18), (x[:8] + (3,0), 19), (x[:8] + (1,2), 18),
                     (x[:6] + (1,1,1,3), 19)):
        b = complement(c, z)
        check(sum(z) == sum(x) and sum(b) == sum(y) and min(b) >= 0)
        check(peak(z, 4) == peak(b, 4) == level, z, b)
    # Section 12.3. The donor and the final list position change order.
    c = (3,3,3,3,3,3,2)
    for w, donor in ((2,1), (1,2)):
        for pair, expected in (((0,3), True), ((1,2), False)):
            row = (3,0,w,0,*pair,donor)
            other = complement(c, row)
            check(sum(row) == 9 and min(other) >= 0)
            check((peak(row) >= 6 and peak(other) >= 6) == expected)
    print("Baseline, three-column change and final-reply adjustment checked")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--live", action="store_true", help="Compare against the Eurostat API")
    args = parser.parse_args()
    saarland()
    numerical_examples()
    finite((4,3,3,2,2,1,1), 6, 5, 5, 2, 2, (334,3,5,5,3,3,2))
    finite((4,3,3,2,1), 5, 4, 5, 2, 2, (66,7,4,4,3,4,2))
    finite((4,3,3,2,1), 4, 3, 7, 3, 3, (48,26,4,4,3,4,3))
    finite((3,2,2,1), 3, 2, 3, 2, 2, (14,8,2,3,2,2,2))
    finite((4,3,3,3,2,2,2,1,1,1), 6, 5, 8, 2, 3, (2291,6,7,7,4,None,2))
    finite((6,4,4,4,3,3,3,1,1,1), 12, 11, 11, 3, 3, (34499,4,7,7,4,None,3))
    if args.live:
        live()


if __name__ == "__main__":
    main()
