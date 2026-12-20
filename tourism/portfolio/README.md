# When one month rules out two seasonal increases

**For 81 of 1,004 negative answers, every shortest explanation depended on checking the two residence groups together.** Each group could still have shown an increase on its own, in a different completion of the table. In 79 comparisons, identifying a specific group that could not have increased took one additional month. In two comparisons it took two.

This retrospective exercise asks which figures support a claim made from an existing table. It does not estimate collection costs. An analyst can choose the supporting months after seeing the table. A reader can verify the implication using just those answers and the public totals.

[One August, two possible increases · PDF](../../docs/assets/seasonal-evidence.pdf) · [Manuscript sources and checks](../../notes/records/)

[All 1,136 comparisons](portfolio.csv) · [Analysis plan and scope correction](PLAN.md) · [Calculate](portfolio.py) · [Check](check.py)

[Replay the figures](https://velvet8418.github.io/what-follows/records.html?lang=en) · [Year and code sensitivity, related work](review/REVIEW.md) · [Check all fixed lists](FIXED.md) · [A ten-question adversary in Lean](ADAPTIVE.md)

The 81 comparisons cover 54 codes in 18 countries and have 266 shortest sets between them. Among the 375 negatives ending in 2024 or 2025, 42 still require incompatibility for every shortest set. Of 167 comparisons decidable without a split, 157 end in 2021 or 2022. The sample should not be treated as a time-invariant pattern.

## A one-month explanation

In Belgium’s Province of Luxembourg (BE34), did domestic and foreign guests **both** spend a larger share of their guest-nights in their own two busiest months in 2022 than in 2021? The answer is no. The following figures are nights in tourist accommodation. The required counts are the smallest integers giving a strict increase in each share.

| Group | 2021 top two | 2021 year | 2022 year | 2022 required | July 2022 disclosed |
|---|---:|---:|---:|---:|---:|
| Domestic | 780,682 | 1,979,519 | 2,007,322 | 791,647 | 347,313 |
| Foreign | 283,390 | 537,312 | 1,193,169 | 629,304 | 226,092 |

July was the only disclosed split. The combined August count was 561,714. Outside July and August the two largest monthly totals were May’s 275,873 and April’s 273,330.

- Without August the domestic pair can reach at most 347,313 + 275,873. The foreign pair can reach at most 275,873 + 273,330. Both fall short.
- To pass, the domestic group therefore needs at least 791,647 − 347,313 = **444,334** August nights. The foreign group needs at least 629,304 − 275,873 = **353,431**.
- Together they would need 797,765 nights in August. The public August total is 236,051 nights short.

Either group alone could pass by taking all of August and using July as its other month. The remaining columns can absorb both residual totals. Before July was disclosed, assigning July and May entirely to domestic guests and August and April to foreign guests allowed both groups to pass. Thus one month really is necessary and sufficient. August alone also works. The shortest list chosen from the margins to work for **all** possible answers has eleven months.

The [Lean proof map](FORMAL.md) checks which individual answers suffice for BE34 and why a fixed list cannot leave two months hidden. Its scope is one comparison.

## What the screen measures

Each comparison fixes the preceding year’s table, both current annual group totals and all twelve current monthly totals. One question gives both current group counts for a month. Every nonnegative integer completion is allowed. Neither group has to use the same months as the other group or as in the preceding year. Consecutive months are optional. A tie does not pass.

**C** is the fewest actual monthly answers sufficient to force the published table’s yes or no decision. **F** is the shortest fixed list guaranteed to decide the question before seeing any current splits. Choosing a certificate with hindsight can carry information. A difference between F and C does not quantify the value of adaptive questioning.

| Months | C for yes | C for no | F for yes | F for no |
|---:|---:|---:|---:|---:|
| 0 | 0 | 167 | 0 | 167 |
| 1 | 0 | 99 | 0 | 0 |
| 2 | 102 | 258 | 0 | 0 |
| 3 | 26 | 89 | 0 | 0 |
| 4 | 4 | 69 | 0 | 3 |
| 5 | 0 | 55 | 1 | 7 |
| 6 | 0 | 75 | 0 | 5 |
| 7 | 0 | 55 | 2 | 21 |
| 8 | 0 | 28 | 6 | 21 |
| 9 | 0 | 33 | 2 | 28 |
| 10 | 0 | 52 | 1 | 61 |
| 11 | 0 | 24 | 120 | 691 |
| **Total** | **132** | **1,004** | **132** | **1,004** |

Only domestic rose in 187 comparisons, only foreign in 202, and neither rose in 615. The margins already ruled out a joint increase in 167 comparisons, including two in which each group individually could have passed (BE22 and ITH2, both ending in 2022). In 24 comparisons every certificate needed at least eleven disclosures. Eleven always suffice because totals imply the last split.

For 143 negative answers at least one shortest certificate relied on incompatibility between the two possible rises. In 62 of these a different certificate of the same size established a particular group’s failure. The remaining 81 are the cases in the opening result. The two largest differences were ES21 ending in 2024 (seven months versus nine to identify a group) and ES62 ending in 2021 (four versus six).

## Exact tests

For previous peak count $p$, previous annual total $B$ and current total $R$, the required count is $\lfloor Rp/B\rfloor+1$. The program tries sets of disclosed months in increasing size.

For a yes certificate, minimize each row’s top-two sum separately. Spread its residual total as evenly as integer capacities allow, saturating small months first. A unit transfer from a larger free cell to a smaller one with room, when they differ by at least two, cannot increase the sum of the two largest entries. Such transfers lead to the balanced minimum. The complementary row is then determined. Both minima must pass.

For a no certificate, try to build **one** completion passing both tests. For each row choose zero, one or two hidden months to use in its pair, together with the largest available disclosed entries. Use zero padding where needed. Let the hidden sets be $A,B$ and let their required contributions be $a,b$, floored at zero. Each must fit within its own residual annual total. With $c(S)$ the sum of monthly capacities on a set, also require

$$
a\le c(A),\qquad b\le c(B),\qquad a+b\le c(A\cup B).
$$

These conditions suffice. First use each set’s exclusive months up to its requirement. The inequalities ensure that the leftover requirements fit together in the overlap. Allocate the remaining nights freely to meet the annual totals. All operations preserve integrality. Failure of every choice certifies no. A negative certificate is marked joint when either group separately could still pass.

The implementation need only examine the four largest remaining capacities. Replace any used smaller month by an unused larger month, keeping its membership in both sets. None of the inequalities becomes harder. For two pairs sharing one month, put the largest capacity in the overlap and give the next largest to the greater requirement. This maximizes the union and provides the two largest possible pair capacities on three months. For disjoint pairs there are three partitions of the largest four. The separate checker uses the project’s general subset enumeration.

For F the [transfer solver](../adaptivity/frontier.py) checks if moving one night between two months can change the decision. A fixed list must touch every such pair. If two completions agreeing on observations differ in decision, a sequence of unit transfers between unobserved months joins them and some transfer changes the answer. With positive capacities the pairs admitting no decision-changing transfer form equivalence classes. A unit can move via an intermediate month by receiving first if it has room or giving first if full. Leaving out a largest class is therefore optimal. See [the fixed-list proof](../adaptivity/TRANSFERS.md).

## Source and reproduction

The project’s [Eurostat extract](../eu27.csv) uses [tour_occ_nin2m](https://doi.org/10.2908/TOUR_OCC_NIN2M), I551–I553. These are guest-nights by residence. They do not establish visitor counts, congestion, or causes. The frozen extract has 2,168 same-code adjacent-year pairs across geographic levels. We used the 1,210 four-character NUTS 2 pairs, excluding 19 with missing monthly counts and another 55 with flags in either year. All remaining annual totals agree with monthly sums and all combined monthly counts agree with the two groups. The 1,136 comparisons cover 245 codes. Counts by ending year from 2021 through 2025 are 211, 212, 234, 239 and 240. Repeated regions and shared years mean these are dependent observations. This describes the extract and does not extrapolate to omitted regions.

From this directory run Python 3.10 or later with no external packages. An optional first argument supplies the path to the tourism directory if the scripts are kept elsewhere.

~~~sh
python -B portfolio.py --check
python -B check.py
~~~

The first script regenerates the CSV in a temporary folder and compares every byte. Omit `--check` to write a replacement CSV. The second checks 839,664 small threshold settings against exhaustive feasible rows, reproduces the 132 positive minima with [questions.py](../questions.py), and uses the general solver on 466,607 sets of size C and C−1 for the 1,004 negative decisions. When C is zero it tests just the empty set. Sufficiency persists on adding observations, so checking all sets one smaller rules out every smaller certificate. The [separate check of all fixed lists](FIXED.md) uses a different solver. Run `python -B check_fixed.py` to reconstruct every fixed cost and verify all reported omissions. `python -B check_ranks.py` tests the unequal-rank extension on small examples.

In the CSV, year is the ending year. dom_up and for_up are strict-rise indicators. example lists one shortest certificate and shortest counts them all. joint counts the joint ones and single_no gives the shortest certificate establishing some individual group’s failure, blank for yes. omit lists the months left out of one optimal fixed list. Month indices start at one. An empty example means the margins suffice.

The calculation is AI-assisted and has not been peer reviewed. Source SHA-256 is `e87aac0a85436e2e1eaee8b8c7f0843c30cbc882a399df4b1bd6ac0c31627712`. The generated CSV uses UTF-8 and LF line endings. Its SHA-256 is `44ecb33b83d8573401c622b221c90b91e3fc20ad7b2e8f1aa9513a9d59dfad70`.
