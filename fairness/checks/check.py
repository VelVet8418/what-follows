"""Python 3. Check each observer's possible rankings after naming goods by pick time."""
from itertools import product, permutations

def universal(word, ranks):
    bundles = [[t for t, a in enumerate(word) if a == i] for i in range(3)]
    for i, own in enumerate(bundles):
        for v in ranks:
            if any(v[t] < max(v[t:]) for t in own):
                continue  # This ranking cannot produce the named pick at time t.
            own_score = sum(v[t] for t in own)
            for j, other in enumerate(bundles):
                if i != j and other:
                    vals = [v[t] for t in other]
                    if own_score < sum(vals) - min(vals):
                        return False
    return True

for m in (5, 6):
    ranks = list(permutations(range(m, 0, -1)))
    valid = {w for w in product(range(3), repeat=m) if universal(w, ranks)}
    expected = set()
    for a,b,c in permutations(range(3)):
        if m == 5:
            expected.add((c,a,b,b,a))
        else:
            for front in permutations((a,b,c)):
                if front.index(a) <= 1:
                    expected.add(front+(c,b,a))
    assert valid == expected
    print(m, len(valid), 'of', 3**m)
