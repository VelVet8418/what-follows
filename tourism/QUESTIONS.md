# How many full months certify a rise in every named group?

Saarland's 2025 July counts prove that at least one residence group increased its share of nights in its two busiest months. July alone leaves the identity open. **June, July and August form the unique shortest set that proves both increases.** The two statements have different quantifiers. The [single-cell audit](one_cell.py) checks the first statement. This audit asks which individual increases follow in *every* compatible table.

One question discloses every group's count for one current month. All current annual group totals and monthly totals across groups are already known. Each question has equal cost. With two groups, one cell plus the public month total determines the full column. With more groups the cost here is still one column. Month numbers and group numbers start at 1.

This is a retrospective masking experiment on already published figures. The search can see the actual answers when selecting the shortest evidence. It does not prescribe a sequence that would be optimal before seeing the answers.

## Run offline

Use Python 3.10 or newer. From this directory, run the following commands with the local snapshot and companion scripts present.

```sh
python questions.py
python -m unittest -v test_questions
```

The first command reads [eu27.csv](eu27.csv) through [series.py](series.py) and prints JSON. The tests also use [one_cell.py](one_cell.py). With a separate JSON input, the only program needed is [questions.py](questions.py). No command downloads or uploads anything.

### Results for the frozen Eurostat extract

The first five rows are all strict reversals in the companion residence screen. Among 1,136 eligible adjacent-year comparisons in 2020–2025, the total Top-2 share fell in 831 and both groups rose in five. DOM and FOR group guests by country of residence, domestic and foreign respectively. PL2 is a separate geographic illustration over two years and only includes non-resident nights. Its two rows are PL21 Małopolskie and PL22 Śląskie. It is excluded from the five and the 1,136.

| Area | Years | Total change in percentage points | Fewest months | Every shortest set of months |
|---|---|---:|---:|---|
| BE31 Brabant wallon | 2023 → 2024 | −0.047285 | 4 | {5, 6, 7, 8} or {5, 7, 8, 9} or {5, 7, 8, 10} |
| DE72 Gießen | 2024 → 2025 | −0.060985 | 3 | {6, 7, 8} |
| DEC0 Saarland | 2024 → 2025 | −0.043278 | 3 | {6, 7, 8} |
| ES64 Ciudad de Melilla | 2024 → 2025 | −0.049552 | 4 | {5, 7, 8, 9} or {6, 7, 8, 9} or {7, 8, 9, 10} |
| FRF1 Alsace | 2023 → 2024 | −0.083872 | 3 | {7, 8, 12} |
| PL2 Southern macroregion, FOR only | 2023 → 2025 | −0.159233 | 3 | {7, 8, 12} or {8, 10, 12} |

For DEC0, the highest current two-month counts consistent with no increase are 443,043 DOM and 137,871 FOR. With only July disclosed, the two separate minima are 373,513 DOM and 117,827 FOR. Each is below its own threshold, but they can come from different tables. With June, July and August disclosed the minima are 450,757 and 149,521. Each clears its own threshold. If July is already known, the only shortest extra set is {6, 8}.

### Try a synthetic example

Save the following object to `example.json` and run `python questions.py --input example.json`. Each table has two group rows and three columns. Leave out the aggregate row. The optional fields default to `h=2`, all groups and no known columns.

```json
{
  "baseline": [[2, 2, 2], [2, 2, 2]],
  "current": [[4, 1, 1], [0, 3, 3]],
  "h": 1,
  "groups": [1, 2],
  "known": []
}
```

The current totals are six per row and four per column. Without disclosures the all-twos table is compatible. Either group's departure from two in any one column forces its largest entry above two. All three one-column sets work. With `"known": [1]` the shortest additional set is empty.

The Python API also returns a counterexample for any particular group whose rise cannot be certified.

```python
from questions import Audit

audit = Audit([[2, 2, 2], [2, 2, 2]], [[4, 1, 1], [0, 3, 3]], h=1)
assert audit.minimum_questions() == ((1,), (2,), (3,))
assert audit.counterexample(1) == ((2, 2, 2), (2, 2, 2))
assert audit.minimum_questions(known=[1]) == ((),)
assert audit.counterexample(1, known=[1]) is None
```

The return value `((),)` means no additional disclosure is needed. The empty tuple `()` means certification is impossible because a specified rise fails even in the supplied table. In JSON those outcomes have minimum counts of 0 and `null`, respectively. A positive baseline and current annual total are required for each target. Untargeted rows can be zero. Every cell must be a nonnegative integer.

## Why the bounds are exact

Let $T_h(x)$ denote the sum of the largest $h$ entries of a row, with $1\le h\le m$. The selected months may be nonconsecutive and can change by group and year. Ties leave the sum unchanged. Denote the baseline row by $b_i$ and the current annual total by $r_i$. The largest current count that avoids a strict share increase is

$$
u_i=\left\lfloor r_i T_h(b_i)/\sum_j b_{ij}\right\rfloor.
$$

Thus strict increase means $T_h(x_i)>u_i$. All decisions use integer arithmetic. Displayed percentage changes are rounded only after comparisons.

### 1. Project onto a single row

Fix the disclosed columns $D$. Each has its actual entries. On the undisclosed columns $J$, let $c_j$ be monthly totals. Target row $i$ has residual mass $R_i=r_i-\sum_{j\in D}x_{ij}$. Every feasible hidden part $z$ obeys

$$
0\le z_j\le c_j,\qquad z_j\in\mathbb Z,\qquad\sum_{j\in J}z_j=R_i.
$$

These conditions suffice. After fixing this row, each remaining column has capacity $c_j-z_j$. Their total equals the other rows' combined residual mass. Fill each other row in turn from the remaining capacities until its residual mass is exhausted. At each step the total remaining capacity equals the total mass still needed, and every remaining row can use every remaining column. This produces an integer completion preserving all disclosed cells. The argument also covers empty residuals.

### 2. Minimize every largest-entry sum at once

For the target row, sort the hidden capacities in increasing order. Divide the remaining mass by the remaining cell count, using integer quotient and remainder. If the smallest capacity is at most the quotient, fill that capacity and repeat. Otherwise give every remaining cell the quotient and one extra unit to as many cells as the remainder. This is integer water filling. It keeps all capacities feasible because the remaining integer capacities exceed the quotient. The first step cannot lower the next quotient. The empty problem has the empty solution.

For an integer threshold $t\ge0$, write $(a)_+=\max(a,0)$. Every feasible hidden part satisfies

$$
\sum_{j\in J}(z_j-t)_+ = R_i-\sum_{j\in J}\min(z_j,t)
\ \ge\ \max\left(0,R_i-\sum_{j\in J}\min(c_j,t)\right).
$$

Water filling attains this bound for every such $t$. If all capacities are filled, equality follows directly. Otherwise let $L$ be the final quotient. The previously saturated cells have capacities at most $L$, and all remaining cells receive $L$ or $L+1$. For $t\le L$, truncating each filled value at $t$ gives exactly the corresponding capacity truncated at $t$. For $t\ge L+1$, all excesses vanish. Integer thresholds exhaust both cases.

For any complete nonnegative integer row $x$,

$$
T_h(x)=\min_{t\in\mathbb Z_{\ge0}}\left(ht+\sum_j(x_j-t)_+\right).
$$

For each threshold the right-hand expression bounds the sum of every choice of $h$ entries from above. Equality holds at the $h$-th largest entry. The disclosed entries add the same excess in every completion for a given threshold. The water-filled row therefore minimizes $T_h$ simultaneously for every $h$, including when disclosed cells appear among the largest. Step 1 gives a full table attaining each target's bound.

### 3. Certify every named group and search for the minimum

For a fixed set of observations, every compatible table has every specified rise exactly when each individual minimum is above its own cap. If any minimum is at most its cap, its completion refutes that universal claim. No common minimizing table is required. In particular, failing to certify each individual increase leaves open whether at least one group must rise. Answering that latter question generally requires joint feasibility.

Search the subsets of the remaining columns in order of increasing size. Return every successful subset at the first successful size. This covers all ties and rules out every smaller set. When only one unknown column remains, each of its entries is already determined by its row total. If the actual table fails even one targeted increase, it remains a counterexample under every disclosure. Otherwise full determination guarantees success. The search is exponential in the number of undisclosed columns, at most $2^{12}$ subsets for a calendar year. One candidate costs $O(gm\log(m+1))$ arithmetic operations for $g$ targets and $m$ columns. Constructing a full counterexample adds $O(nm)$ for $n$ rows.

## Independent checks

The tests enumerate every nonnegative integer table of total four with positive row sums in two shapes, 260 tables of size 2 by 4 and 162 of size 3 by 3. They group tables by both margins and filter each bucket by every possible disclosure mask. An independent oracle takes maxima over subsets of cells and compares shares by cross multiplication. Across 1,526 table and rank combinations, it checks each lower bound, each attained counterexample, and all shortest sets for one or all targets, with either no prior disclosure or column 2 already known. A separate enumeration covers every four-cell capacity vector in $\{0,1,2,3\}^4$ and every feasible integer allocation. For the six published comparisons, the tests verify all 11 shortest sets using only a pair of disclosed entries per group and the public thresholds. They also check a full refuting table for each of the 2,773 other sets of equal or smaller size. Each witness preserves both margins and every disclosure, and a named group fails to rise. These tests supplement the mathematical proof above.

## Scope and provenance

- Eurostat publishes [nights spent at tourist accommodation establishments by month and NUTS 2 region](https://ec.europa.eu/eurostat/databrowser/view/tour_occ_nin2m/default/table?lang=en), dataset `tour_occ_nin2m`. The [regional seasonality article](https://ec.europa.eu/eurostat/statistics-explained/index.php?title=Tourism_statistics_-_seasonality_at_regional_level) defines the two busiest months' share before Map 1. Sources checked 2026-12-20. The derived calculations, masking exercise and synthetic example are by What Follows contributors.
- [source.py](source.py) selects the annual reporting cube, counts in units of nights, NACE I551–I553 and calendar months, keeping flags. The frozen derivative used here has SHA-256 `e87aac0a85436e2e1eaee8b8c7f0843c30cbc882a399df4b1bd6ac0c31627712`. The screen requires twelve nonnegative monthly counts summing to each positive annual figure, no status flags and exact group-to-parent additivity by month. Later live revisions may change these results.
- Treat these as logical implications about supplied published counts. [Eurostat metadata](https://ec.europa.eu/eurostat/cache/metadata/en/tour_occ_esms.htm) describe coverage, statistical revisions and sampling. Published integers may include estimates or imputation. In particular, [Statistics Poland, Tourism in 2025](https://stat.gov.pl/en/topics/culture-tourism-sport/tourism/tourism-in-2025,1,23.html), pp. 138–140, discusses monthly KT-1 reporting and imputation for nonresponse. An overnight stay is a guest-night. A monthly share alone says little about unique visitors, congestion, capacity, daily intensity, statistical significance or policy effects.
- These conclusions assume only the supplied margins and truthful full columns. Extra structural zeros, capacity limits, partial-cell replies, rounding ranges or noisy totals change the feasible set. The shortest sets describe evidence in this snapshot. They are neither a release recommendation for confidential cells nor an estimate of how frequently reversals occur elsewhere.
