"""Test the ten-column control and its 7-, 8- and 9-column submultisets.

From this directory run python -B search_deletions.py. The first check uses
fixed thresholds. The rest retest all totals and thresholds up to symmetry.
Synthetic inputs only. See CHECKS.md for the selection rule and its limits.
"""
from collections import Counter
from itertools import combinations

from search_two import tight, try_batches

BASE = (6, 6, 5, 5, 3, 2, 2, 1, 1, 1)


def control():
    """Both stages of the search must detect the known gap at 10 columns."""
    example = (11, 11, 15, 5)
    assert example in tight(BASE, 7, loss=2, report_depth=True)
    assert try_batches(BASE, 11, 11, 15, 6) is None
    assert try_batches(BASE, 11, 11, 15, 7) == ()
    print('Ten-column control detected at D=5, B2=7.', flush=True)


def scan(m):
    counts = Counter()
    for c in sorted(set(combinations(BASE, m)), reverse=True):
        counts['vectors'] += 1
        counts['grid'] += (sum(c) // 2) * sum(c[:3])**2
        for p in range(5, m):
            for r, u, v, depth in tight(c, p, loss=2, report_depth=True):
                counts['selected'] += 1
                if depth <= 2:
                    counts['shallow'] += 1
                    continue
                first = try_batches(c, r, u, v, depth + 1)
                if first is None:
                    counts['gap'] += 1
                    print('Candidate', c, r, u, v, p, depth, flush=True)
                else:
                    counts['followup' if first else 'fixed'] += 1
    assert counts['selected'] == sum(counts[key] for key in ('shallow', 'fixed', 'followup', 'gap'))
    print(m, dict(counts), flush=True)
    return counts


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Checks require assertions')
    control()
    # Labelled columns of equal capacity are interchangeable.
    expected = {
        7: (27, 70755, 79, 4, 68, 7, 0),
        8: (14, 46008, 65, 4, 51, 10, 0),
        9: (5, 19801, 39, 0, 29, 10, 0),
    }
    keys = ('vectors', 'grid', 'selected', 'shallow', 'fixed', 'followup', 'gap')
    for m, target in expected.items():
        result = scan(m)
        assert tuple(result[key] for key in keys) == target, (m, result)
