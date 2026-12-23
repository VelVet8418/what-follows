# See TWO.md. SPDX-License-Identifier: MIT
"""Repeated minimum L=2, q>=6. See TWO.md."""

from majority import *
from visible import symmetric as perm
from endpoint import ordered_sets
from itertools import product


def afam():
    p = ideals()
    for h in {u - v for u in p for v in p if v < u}:
        base, extra = groups(h)
        for i in range(5, -1, -1):
            mi = frozenset(range(i, 7))

            fixed = base.union(*(g for g in extra if any(m in mi for x, m in g)))
            swapped = frozenset(
                ((x ^ {6, j} if j != 6 and j in x else x), j) for x, m in base for j in mi
            )
            if not swapped <= fixed:
                break
            for choice in subsets([g for g in extra if not g <= fixed]):
                st = fixed.union(*choice)
                if not symmetric(st, mi) or not order_check(st):
                    continue
                yield st, mi


def probe(st, h, mi, lx=None, red=None, L=2):
    @cache
    def go(group, free):
        group = frozenset((x, m) for x, m in group if x & free and free - x - {m})
        if not group:
            return True
        if len(free) == 4:

            def ok(x, m, i):
                z = free - {i}
                if m not in z:
                    return z <= x or not z & x
                if z & x:
                    return False
                if lx is None or x in lx:
                    return True
                if not all((x, j) in st for j in z):
                    return False
                if L == 1:
                    return True
                return x not in red and len(z - mi) <= 1

            return any(all(ok(x, m, i) for x, m in group) for i in free)
        return any(ask(group, free, i) for i in free)

    def ask(group, free, i):
        groups = {}
        for x, m in group:
            label = (
                3 if i == m else x if i in x and h is None else 1 + int(x in h) if i in x else 0
            )
            groups.setdefault(label, set()).add((x, m))
        return all(go(frozenset(g), free - {i}) for g in groups.values())

    return {i for i in T if ask(st, T, i)}


def lows(xs, mi):
    # Sets of margin ≤ gamma-1
    rep = {x: (x - mi) | frozenset(sorted(mi)[: len(x & mi)]) for x in xs}
    for r in ordered_sets(set(rep.values()), frozenset()):
        s = frozenset(x for x in xs if rep[x] in r)
        if any((x - {i} | {j}) not in s for x in s for i in x & mi for j in mi - x):
            continue
        yield s


ALL = [(x, m) for x in TRIPLES for m in T - x]
I = {p: 1 << j for j, p in enumerate(ALL)}
X = [sum(I[x, m] for x, m in ALL if i in x) for i in T]
M = [sum(I[x, m] for x, m in ALL if i == m) for i in T]
Y = [sum(I[x, m] for x, m in ALL if i not in x and i != m) for i in T]
FF = [tuple(i for i in T if maskj >> i & 1) for maskj in range(128)]


def probe_fast(st, h):
    top = sum(I[x, m] for x, m in st)
    high = sum(I[x, m] for x, m in st if x in h)

    @cache
    def go(group, f):
        if not group:
            return True
        if f.bit_count() == 4:
            return any(not group & a for a in fail[f])
        return any(ask(group, f, i) for i in FF[f])

    def ask(g, f, i):
        u = f ^ (1 << i)
        return (
            go(g & Y[i], u)
            and go(g & M[i], u)
            and go(g & X[i] & high, u)
            and go(g & X[i] & ~high, u)
        )

    return {i for i in T if ask(top, 127, i)}


fail = {}
for f, F in enumerate(FF):
    if len(F) != 4:
        continue
    fail[f] = []
    for i in F:
        z = frozenset(F) - {i}
        fail[f].append(
            sum(
                I[x, m]
                for x, m in ALL
                if x.intersection(F) and set(F) - x - {m} and z & x and not z <= x
            )
        )


@cache
def zeroes(z):
    return mask(i for i, p in enumerate(PAIRS) if set(p) <= z)


@cache
def vectors(J, L):
    return [
        tuple(row)
        for row in product(range(L + 1), repeat=7)
        if sum(row) <= L and not any(row[i] for i in T - J)
    ]


@cache
def casesx(x, m, mi, s, L, markers):
    J = T - x
    y = J - {m}
    gm = int(m not in mi)
    if s < gm:
        return []
    p0 = zeroes(x)
    result = []
    for z in vectors(J, L):
        D = sum(z)
        if D - z[m] > s - gm:
            continue
        p = p0 | zeroes(y)
        if D <= s and J & mi:
            p |= zeroes(J)
        if D < L:
            p |= zeroes(x | {m})
        for j in y:
            if (
                z[m] == 0
                or D - z[m] < s - int(m not in mi) - (s - 1 if s >= 1 and m not in mi else 0)
                or (j in markers and D - z[j] <= 1)
                or j in mi
                and D - z[j] <= s + 1
            ):
                p |= zeroes(frozenset((m, j)))

        def add(i, h):
            r = tuple(h if j == i else 3 if j in x else z[j] for j in range(7))
            code = sum(v << (3 * j) for j, v in enumerate(r))
            b = p
            if i != -1 and h <= L - D + z[m]:
                b |= zeroes(x - {i} | {m})
                if (L - D) + z[m] >= h - 1 or h == 0:
                    b |= zeroes(frozenset((m, i)))
            if h == 4:
                b |= zeroes(J & mi)
            result.append((code, b | zeroes(frozenset(j for j in T if r[j] == 0))))

        add(-1, 0)
        for i in x:
            if s == 0 and D == L and i not in mi:
                add(i, 4)
            for h in range(L + s + int(i not in mi) - D, L + 1):
                add(i, h)
    return result


FIRST2 = [(sum(7 << (3 * i) for i in T if a >> i & 1), b) for a, b in FIRST]


def test(rows):
    for a, p in FIRST2:
        ans = {}
        for r, b in rows.items():
            k = r & a
            ans[k] = ans.get(k, p) & b
            if not ans[k]:
                break
        else:
            return True
    return False


def strategy(st, mi, lo, L, allowed=None, roots=T):
    rows = {}
    for x, m in st:
        markers = frozenset(j for j in T - x if (x, j) in st)
        for s in (
            [L + 1]
            if x in lo
            else (allowed[x] if allowed else range(int(bool(markers - mi)), L + 1))
        ):
            for r, b in casesx(x, m, mi, s, L, markers):
                if (
                    allowed
                    and mi - x
                    and any(
                        (r >> (3 * i) & 7) <= L
                        and (
                            (x - {i} | {max(mi - x)}) not in allowed
                            or min(allowed[x - {i} | {max(mi - x)}]) > (r >> (3 * i) & 7)
                        )
                        for i in x
                    )
                ):
                    continue
                rows[r] = rows.get(r, b) & b
    if len(mi) >= 3:
        for a in combinations(T - mi, 3):
            h = frozenset(a)
            if len(mi - h) < 3:
                continue
            if len(mi - h) == 3 and not roots - (mi - h):
                continue
            xs = {x for x, m in st}
            if any(le(x, h) for x in (xs if L == 1 or h not in xs else lo)):
                continue
            if h in xs and allowed:
                continue
            for i in h - mi:
                if allowed and any(
                    le(h - {i} | {max(mi - h)}, x) and min(allowed[x]) < 2 + int(len(x & mi) > 1)
                    for x in xs
                ):
                    continue
                p = zeroes(h - {i}) | zeroes(mi - h)
                for z in vectors(mi - h, L):
                    if sum(z) != L:
                        continue
                    for u in (2, 4) if L == 2 else (4,):
                        if u == 2 and (h - {i} | {max(mi - h)}) not in xs:
                            continue
                        row = tuple(u if j == i else 3 if j in h else z[j] for j in T)
                        r = sum(v << (3 * j) for j, v in enumerate(row))
                        b = p | zeroes(frozenset(j for j in T if row[j] == 0))
                        rows[r] = rows.get(r, b) & b
    return test(rows)


def refine(st, mi, lo, L):
    xs = {x for x, m in st}
    marks = {x: frozenset(j for j in T - x if (x, j) in st) for x in xs}
    bases = sorted({x - mi for x in xs - lo}, key=lambda x: -len(x))

    def rep(x):
        return x | frozenset(sorted(mi)[: 3 - len(x)])

    def strict(x, y):
        return any(
            not perm(st, frozenset(range(i, j + 1))) or i not in mi and j in mi
            for i, j in zip(sorted(x), sorted(y))
            if i < j
        )

    rel = [
        (x - mi, y - mi, int(strict(x, y)))
        for x in xs - lo
        for y in xs - lo
        if x - mi != y - mi and le(x, y)
    ]
    vals = {a: range(int(bool(marks[rep(a)] - mi)), L + 1) for a in bases}
    for v in product(*(vals[a] for a in bases)):
        d = dict(zip(bases, v))
        if any(d[x] + u > d[y] for x, y, u in rel):
            continue
        s = {x: d[x - mi] if x not in lo else L + 1 for x in xs}
        if any(s[x] >= s[y] and (marks[y] - x) - marks[x] for x in xs - lo for y in xs - lo):
            continue
        if any(
            len(marks[x] - mi) >= 1
            and s[x] == 1
            and not perm(st, frozenset(range(min(marks[x] - mi), min(mi))))
            for x in xs - lo
        ):
            continue
        yield s


def roots2(st, mi, lo, s, roots, L):
    rev = frozenset((T - x - {m}, m) for x, m in st)
    for r in roots:
        if any(
            r in x and 2 <= len(mi - x) and s[x] < L and (s[x] != L - 1 or len(mi - x) <= 2)
            for x in s
        ):
            continue
        if any(r in y and not y & mi and s[T - y - {6}] < L for y, m in rev):
            continue
        yield r


def main():
    L = 2
    cnt = Counter()
    for st, mi in afam():
        cnt["ordered"] += 1
        xs = {x for x, m in st}
        for lo in lows(xs, mi):
            if not probe_fast(st, xs - lo):
                continue
            cnt["preliminary"] += 1
            if strategy(st, mi, lo, L):
                continue
            cnt["potential"] += 1
            for s in refine(st, mi, lo, L):
                cnt["labels"] += 1
                allowed = {x: [u] for x, u in s.items()}
                if strategy(st, mi, lo, L, allowed):
                    continue
                lx = lo | {x for x in s if s[x] >= L}
                roots = probe(st, set(s) - lo, mi, lx, {x for x in s if not s[x]}, L)
                if not roots:
                    continue
                cnt["rooted"] += 1
                sub = set(roots2(st, mi, lo, s, roots, L))
                if not sub:
                    continue
                cnt["final"] += 1
                if not strategy(st, mi, lo, L, allowed, sub):
                    print(st, mi, lo, s, sub, flush=True)
                    cnt["exceptions"] += 1
    print(dict(cnt))
    print("exceptions", cnt["exceptions"])
    if cnt["exceptions"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
