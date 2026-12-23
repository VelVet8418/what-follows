# Synthetic benchmark data · 合成基准

Every row is a generated mathematical problem. All counts concern possible integer tables, without a population model or real guest data. These three grids overlap. **Do not add their denominators or their hits.**

| Search axis | Columns | Inclusive upper bound | Raw settings or representatives | Two extra queries |
|---|---:|---:|---:|---:|
| Largest capacity | 6 | 15 | 1,134,580,302 | 0 |
| Largest capacity | 7 | 15 | 4,247,825,076 | 0 |
| Largest capacity | 8 | 12 | 1,746,823,644 | 21 |
| Smaller row total | 6 | 15 | 2,624,105,668 | 0 |
| Smaller row total | 7 | 15 | 16,644,684,884 | 0 |
| Smaller row total | 8 | 12 | 9,713,119,710 | 0 |
| Large-leading-column representatives | 6 | 13 | 1,105,895,601 | 0 |
| Large-leading-column representatives | 7 | 9 | 382,920,000 | 0 |
| Large-leading-column representatives | 8 | 8 | 597,229,610 | 84 |

**[七列仍开放](../SEVEN_PROGRESS.md)。** 限制最大容量、较小行总数和第二大容量是三种不同的排查方式。前两种有交叉，第三种还用了数学压缩。表中原始设置数包括被必要条件提前筛掉的情形。同一布尔决策可以对应多个设置。零命中只能说明列出的有限范围内没找到反例。

## A three-batch strategy

For [one ledger with slack on both sides](../STRICT_EIGHT.md), a third batch reduces the worst case from seven questions to five. These files describe different views of the same 38,452 feasible rows.

* [strict-certificates.csv](strict-certificates.csv) gives every first row `x`, its label, the minimum number of columns that force that label, one such set and the number of minimum sets. Each letter denotes a column from A to H.
* [strict-rounds.csv](strict-rounds.csv) lists the 57 replies after the first two batches that leave both answers possible. It gives every pair that suffices in the final batch and the counts of passing and feasible completions.
* [strict-pass.csv](strict-pass.csv) lists all 147 **passing** transcripts for the specified strategy. The two pair fields give the order of the replies. The last column gives multiplicity, summing to 305. A feasible transcript missing from the table fails. Run `python -B strict_rows.py` in the parent directory to check all three files.

## Three unbounded classes

[Moving a night between two months](../STRICT_FAMILY.md) gives three different cost profiles. These files use column order A to H, which can put D before C in capacity.

* [strict-forms.csv](strict-forms.csv) encodes every passing first row. Each cell `a b c d` denotes $a+bp+ct+dz$ with $z=\max(0,e-2)$. Use just the rows whose `branch` equals $\min(2,e)$. There are 305, 279 and 241 rows on the three branches.
* [strict-classes.csv](strict-classes.csv) lists the 13 representatives at $p=0$. The five cost fields give worst-case optima for the indicated numbers of batches. `roots` lists every optimal first column in sequential play.
* [strict-replays.csv](strict-replays.csv) uses the same fields and adds $p$. It covers 108 triples including the 13 representatives. There are 90 settings up to column permutation. `python -B strict_family.py --full --jobs 3` in the parent directory recomputes every row. The first example above and cases in the search grids can also appear here.

## Files

* [Per-vector results](capacity/) make it possible to reproduce a single capacity vector. There are 230,622 rows across 14 files for the bounded-capacity axis. At seven columns the [layer at maximum 15](capacity/c7-15.csv) adds 38,760 vectors, 1,926,548,654 raw and 4,748,123 retained settings. None requires two extra questions.
* [ranges.csv](ranges.csv) gives disjoint layers **within** each grid and column count. `lower` and `upper` are inclusive. `capacity` uses sorted positive capacities and all thresholds through the top-three capacity sum. `total` fixes the smaller row total and uses bounded representatives. `leader` varies the second capacity with the largest capacity and both totals at least 9, after the compression in [LEADER.md](../LEADER.md). For second capacity $b$, the floor is $\max(9,b)$. This last grid alone does not include the small leading columns or small totals.
* `vectors` counts capacity vectors and `empty` counts empty slices for the total grid. `tails` and `cases` count tails and row-total pairs in the leader grid. Unused fields are zero. `raw` counts parameter settings before necessary filters. `settings` counts retained settings and equals `fixed + follow + hits`. The first two terms have a fixed or adaptive second-list solution within one extra question. Each hit needs two extra questions.
* [two-extra.csv](two-extra.csv) is the union after deduplicating $(c,R,U,V)$. Capacities are in descending order. $R$ is the first total and $U,V$ are inclusive top-three cutoffs. `Cmax` is the largest minimum certificate size. `D B2 F P` are the sequential, two-list, fixed-list and displayed-prefix optima. The last two fields count passing and feasible first rows. Direct replay gives **78** settings with $(D,B_2)=(4,6)$ and **21** with $(5,7)$. Exactly 98 have `Cmax=3`. [One has `Cmax=4`](../STRICT_EIGHT.md). Together they contain 4,336 passing rows in 1,460,651 setting–row pairs. Six of the 21 capacity-grid hits also occur among the 84 leader hits, giving $21+84-6=99$ distinct settings.
* [rounds.csv](../../../../../docs/rounds.csv) is a separate five-instance benchmark. Its 25 rows vary the round budget. [ROUNDS.md](../ROUNDS.md) explains the certificates.

* [round-vectors.csv](round-vectors.csv) and [round-10-9.csv](round-10-9.csv) list 75,757 distinct capacity vectors for the round searches. `raw` counts parameter settings before filtering, `diagonal` counts those requiring $m-2$ questions and $m-2$ rounds. The seven intermediate fields use the general search filters in [ROUND_GRIDS.md](../ROUND_GRIDS.md). Blank means that the general search did not cover that vector. Zero means that the test ran and found none. Use [check_round_vectors.py](../check_round_vectors.py) to reconcile the records.
* [round-grids.csv](round-grids.csv) lists the overlapping general and diagonal round searches. [round-witnesses.csv](round-witnesses.csv) gives one record per distinct setting with at least four rounds needed at optimal cost in the general grid, plus the additional diagonal hits. `rounds` is the fewest rounds attaining `D`. `roots` lists every optimal sequential first question, in displayed order from A. See [ROUND_GRIDS.md](../ROUND_GRIDS.md) for exact coverage, counts and commands.
* [round-ladder.csv](round-ladder.csv) uses the same fields as the round witnesses. It contains 144 nine-column settings from [three formulas](../ROUND_GRIDS.md#constructing-nine-column-cases) through maximum capacity 15. Twelve also occur in the grid. The union has 1,125 distinct settings.
* [ladder-classes.csv](ladder-classes.csv) and [ladder-counts.csv](ladder-counts.csv) share the key `b,j,H,I,R,U,V`. The capacities are `b b b-1 b-2 b-3 b-3 j H I`. Each of the 2,618 rows represents a class in [the unbounded construction](../LADDER.md). A one in `j_unbounded` or `gap_unbounded` makes the listed value of $j$ or $b-j$ a lower bound for that coordinate. Keep $R-U$, $H$ and $I$ fixed and recompute $b,R,U,V$ by the formulas. The costs and possible first questions transfer. Counts are exact only at the listed representative. All 144 direct replays and 12 of the 993 grid hits occur here.
* [decisions.csv](decisions.csv) gives 3,695 exact next-question problems. [decision-holdout.csv](decision-holdout.csv) gives 72 additional cases with different graph signatures. [decision-scores.csv](decision-scores.csv) contains 648 derived scores across two panels and three input conditions. [graph-scores.csv](graph-scores.csv) gives 288 further scores on four representations of the 72 held-out graphs. Both files report one row per item and condition, including invalid replies. The same 72 cases occur in both files. See [DECISIONS.md](../DECISIONS.md) for definitions and limitations.

* [decision-shift.csv](decision-shift.csv) adds 80 deep cases. [shift-scores.csv](shift-scores.csv) covers the 320 presentations in the [letter-map comparison](../SHIFT.md). The key is `id,arm`. For a valid answer, `decoded_column` is the selected column in the original ledger and `predicted_depth` is the reported number of questions. Both fields and the two error fields are blank on invalid answers. `regret` is the excess cost of the chosen column, and `depth_delta` is the signed prediction error. `relaxed_both` allows surrounding text with one valid object. `total_tokens` is the service-reported combined count. `elapsed_ms` is per-call latency.

* [repeat-scores.csv](repeat-scores.csv) repeats all 320 inputs from `shift-scores.csv` using the same schema and `panel=repeat`. Join the two files on `id,arm`. They represent 80 underlying tasks. [REPEAT.md](../REPEAT.md) defines the four-call score, agreement and sensitivity checks.

* [decision-factor.csv](decision-factor.csv) gives 128 new states, each with different complete and unread capacity vectors. The [four representations and two maps](../FACTOR.md) produce 1,024 distinct prompts. The optimal depth always equals the number of unread columns minus two.

At eight columns the [three computational minima](../EIGHT_LIMITS.md) are 9 for the largest capacity, 7 for the second and 13 for the smaller row total. The same witness reaches all three. With the second capacity at most 8, the 84 leader records reduce to six isolated cases and 72 representatives of one unbounded family after identifying row swaps.

For the seven-column total grid the 15 layers contain 96,484,248 capacity vectors counted by layer, including 120 with insufficient total mass. The initial filters retain 535,275,628 settings. Fixed lists settle 529,063,097 of those within one question of the sequential optimum and two batches settle the other 6,212,531. The [verifier](../check_release.py) recomputes the raw denominator and hit count in each layer. Rechecking all negative classifications additionally requires rerunning the grid programs.

## Replication

From the parent directory, `python -B check_release.py --full` recomputes all five costs and both counts for every published hit using direct projections of labelled rows. It checks layer sizes and accounting identities. It does not rerun the large negative searches. For a fresh scan follow [the search guide](../LEADER.md) using each `m` and `upper` in [ranges.csv](ranges.csv). Select `rank_grid.py` for capacity, `total_grid.py` for total and `leader_grid.py` for leader. On capacity and leader runs use `--layer` exactly when `lower` equals `upper`. Require a complete run, then compare the final counts. The optional C implementation, parsing and enumeration are outside the Lean proofs.
