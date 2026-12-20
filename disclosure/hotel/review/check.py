"""Independent arithmetic check. Optionally read the issuer's two HTML filings.
Usage: python check.py [hlt-20241231.htm hlt-20251231.htm]
Run without -O. Standard library only.
"""
from html.parser import HTMLParser
from pathlib import Path
import re
import sys


# Each tuple contains the six revenue lines, the two country totals, the
# three segment fees, amortization and the positive elimination magnitude.
data = {
    2024: ((2600, 369, 290, 1255, 232, 6428), (8779, 2395), (2622, 427, 290), 50, 30),
    2025: ((2780, 376, 313, 1233, 252, 7085), (9523, 2516), (2806, 437, 332), 57, 49),
}


class Tables(HTMLParser):
    """Read visible table rows in order, independently of inline fact IDs."""
    def __init__(self):
        super().__init__()
        self.tables = []
        self.row = None
        self.members = {}
        self.context = None
        self.numeric_contexts = set()

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        if tag == 'table':
            self.tables.append([])
        if tag == 'tr':
            self.row = []
        if tag == 'xbrli:context':
            self.context = attrs['id']
            self.members[self.context] = []
        if tag == 'ix:nonfraction':
            self.numeric_contexts.add(attrs['contextref'])

    def handle_data(self, text):
        if self.row is not None:
            self.row.append(text)
        if self.context is not None:
            self.members[self.context].append(text.strip())

    def handle_endtag(self, tag):
        if tag == 'tr' and self.row is not None:
            self.tables[-1].append(' '.join(' '.join(self.row).split()))
            self.row = None
        if tag == 'xbrli:context':
            self.context = None

    def identify(self, label, year):
        marker = f"{year} {year-1} {year-2}"
        candidates = [t for t in self.tables if marker in t and
                      any(row.startswith(label) for row in t)]
        [table] = candidates
        return table


def read_filing(file, year):
    parser = Tables()
    parser.feed(Path(file).read_text(encoding='utf-8-sig'))
    parser.close()
    assert parser.numeric_contexts and parser.members
    for context in parser.numeric_contexts:
        members = parser.members[context]
        if 'country:US' in members:
            assert 'hlt:FranchiseandlicensingfeesMember' not in members
        if 'us-gaap:IntersegmentEliminationMember' in members:
            assert 'us-gaap:ManagementServiceIncentiveMember' not in members
    segment = parser.identify('Intersegment fees elimination', year)
    [ops] = list(
        t for t in parser.tables if f"{year} {year-1} {year-2}" in t
        and 'Revenues' in t and any(row.startswith('Incentive management fees') for row in t)
        and any(row.startswith('Total revenues') for row in t))
    ops = ops[:1 + next(j for j, r in enumerate(ops) if r.startswith('Total revenues'))]
    [country] = [t for t in parser.tables if f'{year} {year-1} {year-2}' in t
                 and any(r.startswith('U.S. $') for r in t)
                 and any(r.startswith('All other (1)') for r in t)]
    amort = parser.identify('Recognized as a reduction of franchise and licensing fees', year)
    assert any(row.startswith('Base and other management fees (1)') for row in segment)
    assert any(row.startswith('Incentive management fees (1)') for row in segment) == (year == 2025)
    for y in range(2024, year + 1):
        def value(table, label, deduction=False):
            [row] = [r for r in table if r.startswith(label) and
                     re.match(r'^[ ()$0-9]+$', r[len(label):].replace(',', ''))]
            raw = row[len(label):].replace('(1)', '').replace('(2)', '').replace(',', '')
            nums = re.findall(r'\d+', raw)
            assert len(nums) == 3 and (raw.count('(') == 3 if deduction else '(' not in raw)
            return int(nums[year - y])
        fees = ('Franchise and licensing fees', 'Base and other management fees',
                'Incentive management fees')
        own = 'Ownership' if year == 2025 else 'Owned and leased hotels'
        costs = ('Cost reimbursement revenues' if year == 2025
                 else 'Other revenues from managed and franchised properties')
        rows = tuple(value(ops, k) for k in (*fees, own, 'Other revenues', costs))
        geo = (value(country, 'U.S. $'), value(country, 'All other'))
        sf = tuple(value(segment, k) for k in fees)
        a = value(segment, 'Amortization of contract acquisition costs', True)
        e = value(segment, 'Intersegment fees elimination', True)
        assert a == value(amort, 'Recognized as a reduction of franchise and licensing fees and base and other management fees')
        assert sum(rows) == value(ops, 'Total revenues') == value(segment, 'Total revenues')
        assert sum(sf) == value(segment, 'Management and franchise')
        assert sum(sf) + rows[3] == value(segment, 'Segment revenues')
        assert (rows, geo, sf, a, e) == data[y]
        print(year, 'filing agrees for', y)


def ranges(y):
    rows, (us, other), sf, a, e = data[y]
    assert sum(rows) == us + other
    assert sum(sf) + sum(rows[3:]) - a - e == sum(rows)
    f, b, i = (x - z for x, z in zip(sf, rows))
    assert min(f, b, i) >= 0 and f + b + i == a + e
    # Any integer total up to the sum of nonnegative integer capacities
    # can be filled by successively consuming the available capacity.
    geo = (max(0, rows[0] - other), min(us, rows[0]))
    raw_i = (max(0, e - f - b), min(i, e))
    raw_b = (max(0, e - f - i), min(b, e))
    policy_b = (max(0, e - i - f), min(b, e - i))
    assert policy_b[0] <= e - i <= policy_b[1]
    return geo, raw_i, raw_b, (i, i), policy_b, (e-i, e-i), (max(0, i-1), i+1)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O.')
    if len(sys.argv) == 3:
        read_filing(sys.argv[1], 2024)
        read_filing(sys.argv[2], 2025)
    elif len(sys.argv) != 1:
        raise SystemExit(__doc__)
    changes = [(lo - high, hi - low) for (low, high), (lo, hi) in zip(ranges(2024), ranges(2025))]
    assert changes == [(-2336, 2575), (0, 19), (-26, 41), (19, 19), (-26, 22), (0, 0), (17, 20)]
    print('Geographic, incentive/base margins, incentive/base policy, base with no franchise elimination, rounded incentive envelope')
    print(changes)
    rows, _, sf, a, e = data[2025]
    for gap_i, shift in [(19, 0), (10, 9)]:
        amort = (26, 31, 0)
        elim = (0, e-gap_i, gap_i)
        residual = (0, -shift, shift)
        assert sum(amort) == a and sum(elim) == e and sum(residual) == 0
        assert tuple(sum(t) for t in zip(rows, amort, elim, residual)) == sf
