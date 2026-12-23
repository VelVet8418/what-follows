# 从两批到三批，少问两列 · A third batch saves two questions

八个月的合计依次为 **12、9、9、7、4、2、2、1**。这八个月里，第一组合计 17，第二组合计 29。每组各选自己最忙的三个月，第一组要达到 16，第二组要达到 24。可以有多种达标方式，两行都允许有一些数量留在最忙的三个月之外。

**只许发两次清单，最坏要查 7 个月。允许发第三次，查 5 个月就够了。** 即使每次只问一个月，也无法保证比 5 次更少。若已经知道完整账本，只需要出示能说服别人的最短证据，每本最多出示 4 个月。

| Quantity | Exact value | Lean check |
|---|---:|---|
| Largest minimum certificate | 4 | [certificates](formal/StrictEightCert.lean) |
| Sequential optimum | 5 | [upper strategy](formal/StrictEightPlan.lean) · [exact costs](formal/StrictEight.lean) |
| Fixed list, displayed prefix, two batches | 7 for each | [exact costs](formal/StrictEight.lean) |
| At most $k$ batches for any $k\ge3$ | 5 | [rule and round_costs](formal/StrictEightRounds.lean) |

[38,452 rows with minimum certificates](data/strict-certificates.csv) · [57 unresolved replies after the first three columns](data/strict-rounds.csv) · [147 passing transcripts](data/strict-pass.csv) · [Python checks](strict_rows.py)

This example is the first member of [a three-parameter family](STRICT_FAMILY.md). Moving one unit between two columns can change the three-batch cost from 5 to 6 and back to 5 while keeping the two row totals and both cutoffs fixed.

## A strategy you can run by hand

Call the columns A through H in order. All entries are nonnegative integers. Every first row $x$ with $x_i\le c_i$ and sum 17 is possible. The second row is $c-x$. Write the letter of a column for its first-row answer. An answer determines both entries in that column. Cost is the number of columns read, and the requests in a batch are chosen before seeing any answer to that batch.

**First ask D.** The next two lists each have two columns.

| D | Second batch | When to ask F and G in batch 3 | Otherwise ask |
|---|---|---|---|
| 0 through 4 | A and E | $12\le A+E\le14$ | B and C |
| 5 through 7 | B and C | $D+\max(B,C)=14$ | A and E |

Use [the passing table](data/strict-pass.csv) to read the final answer. Match the five numbers in order, using the column pairs indicated by the strategy. A feasible transcript absent from this table fails. The final field counts how many feasible rows produce that passing transcript. The Lean checker proves the rule using the same positive table encoded as bits. For a fixed first three answers, the final replies $i,j$ correspond to bit $13i+j$.

For example, take $x=(0,0,6,6,4,0,0,1)$. D returns 6, so ask B and C. Their answers are 0 and 6. The larger of them plus D is 12, so finish with A and E. The answers 0 and 4 give a passing transcript. In the complete ledger the two peaks are 16 and 24.

The direct search finds D to be the only first question that guarantees depth five. The policy always requests five columns for simplicity. With $D=2$, for instance, all 5,957 completions already fail. Across the whole ledger, 57 distinct replies to the first two batches still allow both answers. These replies cover 3,185 rows, 287 of them passing. [All possible last pairs](data/strict-rounds.csv) are given for those replies.

## Why two batches need seven questions and sequential play needs five

Take any first list costing at most six. Its set of distinct columns is one of 247 possibilities, including the empty set. A collection of 27 passing rows supplies an attainable first reply for every such set. Whatever the second list asks, if the total cost is at most six it leaves a pair unread. Within the chosen reply class some passing completion can be changed just on that pair to give a failing one. Both lists see identical answers. [The proof](formal/StrictEight.lean) checks all the replies and also covers lists with repeated columns. A fixed list of seven always works by subtraction.

The rank-three bound $B_2\le D+2$ now implies $D\ge5$, where $D$ here denotes optimal sequential cost. The explicit three-batch strategy reaches five. The separate [sequential plan](formal/StrictEightPlan.lean) has 61 different query nodes after sharing identical continuations.

## A four-column certificate

The same passing row $x=(0,0,6,6,4,0,0,1)$ is useful again. Each line below is a feasible failure which differs from $x$ on just the indicated pair.

| Pair | Failing first row |
|---|---|
| C, G | 0 0 4 6 4 0 2 1 |
| D, F | 0 0 6 4 4 2 0 1 |
| B, E | 0 1 6 6 3 0 0 1 |
| A, H | 1 0 6 6 4 0 0 0 |

The four pairs are disjoint. Any certificate must meet every pair. Reading C, D, E and H fixes all the positive entries, hence the whole row.

The [upper bound](formal/StrictEightCert.lean) is more general. If a pass requires at most $t$ units outside some $h$ chosen entries of the first row, every passing row has at most $h+t$ positive entries. An input with at most that many positives is fixed by reading all its positives. On an input with more, read any $h+t$ of them. A passing completion would have to put all the mass there. The original input has mass left over, so no passing completion is possible. This gives certificates of size at most $h+t$ for **both** answers. Here $h=3,t=1$.

| Minimum certificate size | Failure | Pass |
|---:|---:|---:|
| 1 | 20,856 | 0 |
| 2 | 17,126 | 18 |
| 3 | 165 | 233 |
| 4 | 0 | 54 |
| **All** | **38,147** | **305** |

## Two computational minima with slack on both sides

Among positive eight-column ledgers with $B_2-D=2$ **and both cutoffs strictly below their row totals**, the minimum largest capacity is **12** and the minimum second-largest capacity is **9**. This example achieves both together. It also achieves both minima if the extra condition is instead a largest minimum certificate of at least four.

* The complete [capacity layers](data/ranges.csv) through 11 cover 788,435,790 settings. All nine hits have a cutoff equal to a row total. Cutoffs above the relevant maximum give a constant no. On a positive row, any cutoff below one can be replaced by one. Totals through 12 are already excluded by [the total grid](EIGHT_LIMITS.md), so the latter change preserves strictness here.
* With second-largest capacity at most 8, [the complete classification](EIGHT_LIMITS.md#classification-when-the-second-capacity-is-at-most-eight) again has a cutoff equal to a row total in every case, including the unbounded family. The reduction preserves the slacks. An equality row implies certificate cost at most three by the support bound with $t=0$, interchanging the two rows if necessary.

These lower bounds use completed searches and written reductions. The Lean theorems above establish the positive instance, its costs, the routing rule and the general certificate bound. The unique first question, histogram and counts are separate computations. The instance was identified while extending the bounded-capacity scan beyond 11. No classification above the stated limits is implied.

## Reproduce

From this directory use Python 3.10+ with assertions enabled. The first command reconstructs all three CSVs in memory and checks the bit table in the Lean source. The second rebuilds the sequential strategy, 27 adversary rows and four opposite completions. Run both offline with only the standard library.

~~~sh
python -B strict_rows.py
python -B strict_material.py
~~~

From the repository root, run `python -B tools/check.py --track proofs --proofs-only --lean lean` with Lean 4.37.1. To repeat the exclusions see [the search guide](LEADER.md) and [the per-vector data](data/README.md). Independent review is welcome.
