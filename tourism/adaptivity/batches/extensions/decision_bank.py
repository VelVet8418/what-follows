"""Rebuild the synthetic next-question census from complete labelled rows.

Only Python 3.10+ and the standard library are needed. The bit positions
below identify feasible rows, not thresholds or scores.
SPDX-License-Identifier: MIT
"""
from collections import Counter, defaultdict
import csv
from functools import cache
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path

LETTERS = 'ABCDEFGH'
DATA = Path(__file__).resolve().parent / 'data'
FIELDS = ('id z capacities R U V known values feasible passing depth optimal '
          'cost_A cost_B cost_C cost_D cost_E cost_F cost_G cost_H '
          'largest balanced ambiguous all_balanced all_ambiguous panel').split()


def ledger(z):
    return (15+z, 8, 6, 4, 2, 2, 1, 1), 17, 17, 17+z


def completions(c, r):
    """Enumerate B through H in lexical order. The public total fixes A."""
    for rest in product(*(range(w+1) for w in c[1:])):
        first = r-sum(rest)
        if 0 <= first <= c[0]:
            yield (first,)+rest


class Game:
    def __init__(self, c, r, u, v):
        assert len(c) == 8 and min(c) > 0 and tuple(sorted(c, reverse=True)) == c
        self.c, self.r, self.u, self.v = c, r, u, v
        self.cells = [defaultdict(int) for _ in c]
        self.good = []
        self.yes = self.no = 0
        for j, row in enumerate(completions(c, r)):
            flag = 1 << j
            for i, a in enumerate(row):
                self.cells[i][a] |= flag
            other = [w-a for w, a in zip(c, row)]
            if sum(sorted(row)[-3:]) >= u and sum(sorted(other)[-3:]) >= v:
                self.yes |= flag
                self.good.append(row)
            else:
                self.no |= flag
        self.full = self.no | self.yes
        self.value = cache(self._value)

    def mixed(self, group):
        return bool(group & self.yes and group & self.no)

    def compatible(self, cols, reply):
        group = self.full
        for i, a in zip(cols, reply, strict=True):
            group &= self.cells[i].get(a, 0)
        return group

    def choice(self, group, i):
        """Cost of querying i, or None when its reply is already forced."""
        worst = 0
        for mask in self.cells[i].values():
            child = mask & group
            if child == group:
                return None
            if self.mixed(child):
                worst = max(worst, self.value(child))
        return worst+1

    def _value(self, group):
        if not self.mixed(group):
            return 0
        return min(cost for i in range(8) if (cost := self.choice(group, i)) is not None)

    def summary(self, group, hidden):
        return {LETTERS[i]: [(a, (b & self.yes).bit_count(), (b & self.no).bit_count())
                             for a, mask in sorted(self.cells[i].items()) if (b := mask & group)]
                for i in hidden}

    def cases(self, sizes):
        # Every mixed state contains a passing completion. Its answers
        # generate the state. Retain one order for each equal-capacity block.
        for size in sizes:
            for cols in combinations(range(8), size):
                same = [(i, i+1) for i in range(7) if self.c[i] == self.c[i+1]]
                if any(j in cols and i not in cols for i, j in same):
                    continue
                hidden = [i for i in range(8) if i not in cols]
                replies = {tuple(row[i] for i in cols) for row in self.good}
                for reply in sorted(replies):
                    known = dict(zip(cols, reply))
                    if any(j in known and known[i] < known[j] for i, j in same):
                        continue
                    group = self.compatible(cols, reply)
                    if not self.mixed(group):
                        continue
                    costs = {LETTERS[i]: self.choice(group, i) for i in hidden}
                    if None in costs.values() or len(set(costs.values())) == 1:
                        continue
                    assert max(costs.values()) == min(costs.values())+1
                    yield cols, reply, group, costs

    def describe(self, cols, reply, group, costs):
        stats = self.summary(group, [LETTERS.index(a) for a in costs])
        def best(values):
            return ''.join(k for k, val in values.items() if val == min(values.values()))
        balance = best({a: max(p+n for _, p, n in vals) for a, vals in stats.items()})
        unresolved = best({a: max((p+n for _, p, n in vals if p and n), default=0)
                           for a, vals in stats.items()})
        assert min(costs.values()) == self.value(group)
        return dict(capacities=' '.join(map(str, self.c)), R=self.r, U=self.u, V=self.v,
                    known=''.join(LETTERS[i] for i in cols), values=' '.join(map(str, reply)),
                    feasible=group.bit_count(), passing=(group & self.yes).bit_count(),
                    depth=min(costs.values()), optimal=best(costs),
                    **{'cost_'+a: costs.get(a, '') for a in LETTERS},
                    largest=next(iter(costs)), balanced=balance[0], ambiguous=unresolved[0],
                    all_balanced=balance, all_ambiguous=unresolved)


def census():
    records = []
    for z in range(3):
        game = Game(*ledger(z))
        buckets = defaultdict(list)
        for cols, reply, group, costs in game.cases(range(1, 5)):
            key = sha256(repr((z, cols, reply, 'next-v1')).encode()).hexdigest()[:16]
            desc = game.describe(cols, reply, group, costs)
            buckets[len(cols)].append(dict(id=key, z=z, **desc))
        assert set(buckets) == {1, 2, 3, 4}
        for size, bucket in sorted(buckets.items()):
            assert len(bucket) >= 12
            for j, case in enumerate(sorted(bucket, key=lambda a: a['id'])):
                records.append(dict(**case, panel=int(j < 12)))
            print('z', z, 'known', size, 'states', len(bucket), flush=True)
        game.value.cache_clear()
    assert len(records) == len({r['id'] for r in records})
    return sorted(records, key=lambda a: a['id'])


def stats(records):
    counts = Counter()
    for row in records:
        counts['states'] += 1
        counts['unique'] += len(row['optimal']) == 1
        for k in ('largest', 'balanced', 'ambiguous'):
            counts[k] += row[k] in row['optimal']
        for k in ('all_balanced', 'all_ambiguous'):
            counts[k+'_fail'] += set(row[k]).isdisjoint(row['optimal'])
    return dict(counts)


def load(name='decisions.csv'):
    with (DATA / name).open(encoding='utf8', newline='') as stream:
        return list(csv.DictReader(stream))


def write(name, fields, rows):
    with (DATA / name).open('w', encoding='utf8', newline='') as stream:
        out = csv.DictWriter(stream, fieldnames=fields, lineterminator='\n')
        out.writeheader()
        out.writerows(rows)


def check_census(rebuild=False):
    rows = census()
    if rebuild:
        write('decisions.csv', FIELDS, rows)
    assert [{k: str(v) for k, v in row.items()} for row in rows] == load()
    panel = [row for row in rows if row['panel']]
    assert (len(rows), len(panel)) == (3695, 144)
    print('census', stats(rows))
    print('panel', stats(panel))
    return rows


if __name__ == '__main__':
    import argparse
    if not __debug__:
        raise SystemExit('Use Python without -O.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='regenerate decisions.csv')
    check_census(parser.parse_args().write)
    print('PASS')
