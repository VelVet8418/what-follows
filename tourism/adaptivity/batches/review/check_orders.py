"""Finite, independent transcript checks for Sections 3 and 4.

Run with python -B check_orders.py. No external dependencies or files.
Capacities are indexed by the roles in the proof, in arbitrary display order.
"""
from collections import Counter
from itertools import permutations, product


def top_two(row):
    u, v = sorted(row)[-2:]
    return u + v


def decision(row, cap, R, U, V):
    assert sum(row.values()) == R
    assert row.keys() == cap.keys()
    assert all(0 <= row[i] <= cap[i] for i in cap)
    return top_two(row.values()) >= U and top_two(cap[i] - row[i] for i in cap) >= V


def shift(row, i, j):
    assert i != j
    other = row.copy()
    other[i] -= 1
    other[j] += 1
    return other


def endings(fixed, hidden, cap, R, U, V):
    """Enumerate every split on the two unrevealed, active columns."""
    i, j = hidden
    free = R - sum(fixed.values())
    result = {}
    for q in range(max(0, free - cap[j]), min(free, cap[i]) + 1):
        row = fixed | {i: q, j: free - q}
        verdict = decision(row, cap, R, U, V)
        result.setdefault(verdict, row)
    assert result.keys() == {False, True}
    return result


def check_uniqueness(g, t, alpha, donor, entries, r, counts):
    """Section 3, including the small cases n=2 and zero ordinary list."""
    T = t + 1
    movable = alpha <= T
    G = ["v"] + [f"g{i}" for i in range(1, g)]
    M = G + ["u", "p"] + (["a"] if movable else [])
    k = len(M)
    S = M + ["j"]
    cap = {i: T for i in M}
    cap.update(a=max(alpha, T), b=3*T, u=2*T, v=2*T + int(r < t), j=donor)
    J = r + sum(entries) + donor - 1
    assert r == max(0, J - g*t - donor + 1)
    U, V = alpha + T, cap["b"] + cap["u"] - r
    R = U + J
    initial = {"b": r} if movable else {"b": r, "a": alpha}
    values = ([alpha] if movable else []) + list(entries)
    assert len(values) == g + int(movable)
    assert not any(entries) or entries[-1] > 0

    # Count only queries inside S. All other coordinates are identical in
    # the two completions through k-1 such queries. Their interleaving is free.
    for order in permutations(S, k - 1):
        fixed = initial.copy()
        reserved = False
        used = 0
        for step, i in enumerate(order, 1):
            if i in {"u", "v"} and not reserved:
                reserved = True
                answer = 0
            elif i == "j":
                answer = donor - int(not any(entries))
            else:
                answer = values[used]
                used += 1
            if step == k - 1 and not reserved and any(entries):
                assert answer >= 1
                answer -= 1
            fixed[i] = answer
        hidden = [i for i in S if i not in fixed]
        endings(fixed, hidden, cap, R, U, V)
        if not reserved:
            assert set(hidden) == {"u", "v"}
            assert R - sum(fixed.values()) == T
            yes, no = fixed | {"u": 0, "v": T}, fixed | {"u": 1, "v": t}
            key = "both hidden, no reduction" if not any(entries) else (
                "both hidden, reduce donor" if order[-1] == "j" else
                "both hidden, reduce last list entry")
        else:
            key = "zero reserved, donor " + ("asked" if "j" in fixed else "hidden")
            first, last = hidden
            q = donor if last == "j" else max(1, entries[-1])
            yes, no = fixed | {first: T, last: q-1}, fixed | {first: t, last: q}
        assert decision(yes, cap, R, U, V)
        assert not decision(no, cap, R, U, V)
        counts[key] += 1
        if not movable:
            # Use the prescribed passing split. An arbitrary passing split
            # could put more than T on one of the two hidden columns.
            no = shift(yes, "a", "b")
            assert not decision(no, cap, R, U, V)
            for next_query in hidden:
                assert all(yes[i] == no[i] for i in (*order, next_query))
                counts["extensions with a large companion"] += 1


def check_timing(g, t, alpha, K, block, tail, counts):
    """Section 4 with a structural second-row witness unique by capacity."""
    T = t + 1
    movable = alpha <= T
    M = [f"g{i}" for i in range(g)] + ["p"] + (["a"] if movable else [])
    W, L = ["b", "c"], [f"l{i}" for i in range(len(tail))]
    k = len(M)
    cap = {i: T + int(i != "p") for i in M}
    cap.update(a=max(alpha, T), b=4*T, c=4*T + 1)
    cap.update({i: t for i in L})
    U, V = alpha + T, cap["b"] + cap["c"] - K
    R = U + K + sum(block) + sum(tail)
    assert cap["c"] + max(cap[i] for i in cap if i not in W) < V
    assert block[-1] < t
    high = dict(zip(L, tail))
    low = high.copy()
    low[next(i for i in L if high[i])] -= 1
    early = ([alpha] if movable else []) + list(block[:-1])
    assert len(early) == k - 2

    for order in permutations(cap, g + 2):
        xm, xw = [], []
        chosen = None
        final = None
        row = {}
        # Finish unasked roles with M before L. Observed replies are made
        # only from the current index and already observed prefix.
        for i in (*order, *M, *L, *W, "a"):
            if i in row:
                continue
            if i in M:
                if len(xm) < k - 2:
                    ans = early[len(xm)]
                elif len(xm) == k - 2:
                    if chosen is None:
                        ans, final = T, block[-1]
                    else:
                        ans, final = block[-1], T
                else:
                    ans = final
                xm.append(i)
            elif i in W:
                ans = K if not xw else 0
                xw.append(i)
            elif i in L:
                if chosen is None:
                    if len(xm) == k - 1:
                        assert final == block[-1] and final < t
                        chosen = low
                        final += 1
                    else:
                        chosen = high
                ans = chosen[i]
            else:
                assert i == "a" and not movable
                ans = alpha
            row[i] = ans
        assert decision(row, cap, R, U, V)
        seen = sum(i in M for i in order)
        if seen <= k - 2:
            donor, target = (xm[-1], xm[-2]) if row[xm[-1]] == T else (xm[-2], xm[-1])
            key = "two or more hidden in M"
        elif seen == k - 1 and row[xm[-1]] == T:
            donor, target = xm[-1], xw[-1]
            key = "T hidden"
        elif seen == k - 1 and not movable and "a" not in order:
            donor, target = "a", xm[-1]
            key = "last small entry and large companion hidden"
        elif seen == k - 1 and any(i in L for i in order):
            assert chosen == low
            donor, target = xm[-1], xw[-1]
            key = "last small entry raised"
        elif seen == k and not movable and "a" not in order:
            donor, target = "a", xw[-1]
            key = "M exhausted, large companion hidden"
        else:
            assert not any(i in L for i in order)
            donor, target = next(i for i in L if high[i]), xw[-1]
            key = ("M exhausted" if seen == k else "last small entry hidden") + ", L untouched"
        assert donor not in order and target not in order
        other = shift(row, donor, target)
        assert not decision(other, cap, R, U, V)
        counts[key] += 1


def report(name, cases, counts):
    print(name, "-", cases, "parameter choices")
    for key in sorted(counts):
        print(f"  {key} = {counts[key]}")
    print("  total =", sum(counts.values()))


def main():
    assert __debug__, "Assertions must remain enabled."
    counts = Counter()
    cases = 0
    for g, t in product((1, 2, 3), (1, 2, 3)):
        lists = {(0,)*g, (t,)*g, (0,)*(g-1) + (1,), (1,)*g}
        for alpha, donor, entries in product((t, t+1, t+2), sorted({1, t}), sorted(lists)):
            for r in (range(t+1) if entries == (t,)*g else (0,)):
                check_uniqueness(g, t, alpha, donor, entries, r, counts)
                cases += 1
    report("Section 3", cases, counts)
    counts = Counter()
    cases = 0
    for g, t in product((1, 2), (1, 2, 3)):
        blocks = {(0,)*g, (t,)*(g-1) + (t-1,)}
        tails = {(1,), (t,), (t, t), (0, 1)}
        for alpha, K, block, tail in product((t, t+1, t+2), (0, t), sorted(blocks), sorted(tails)):
            check_timing(g, t, alpha, K, block, tail, counts)
            cases += 1
    report("Section 4", cases, counts)


if __name__ == "__main__":
    main()
