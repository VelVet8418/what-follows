# One example reaches three minima · 同一本账同时达到三个最小值

八列容量均为正，两个门槛各看本行最大的三项。如果限制为两批会多问两次，最大列至少为 **9**，第二大列至少为 **7**，较小的行总数至少为 **13**。这三个界可以在同一本账上同时达到。若第二大列恰好是 7，在交换两行和调整列序后，也只有这一本。

The conclusions are computational. The [positive example](formal/EightExact.lean) and the [two reductions](LEADER.md) have Lean proofs. The exclusions depend on complete finite searches. [The data](data/) give layer counts and all positive cases. Rechecking a negative layer requires running its search.

**What if neither row has to concentrate its entire total in three columns?** With both cutoffs strictly below the corresponding totals, the first two minima rise from 9 and 7 to **12 and 9**. A [single example](STRICT_EIGHT.md) attains both. Its worst-case cost drops from seven to five at the third batch, and its largest minimum certificate has size four. The lower bounds use the capacity search through 11 and the second-capacity classification below.

## Three bounds

Take eight positive integer capacities in descending order, with ties allowed. Two nonnegative integer rows add up to these capacities and have public totals. A pass means that the largest three entries in **each** row sum to at least that row's inclusive cutoff. A query reveals both entries in a column. Let $D$ be the worst-case optimum with sequential queries and $B_2$ the optimum when the lists must be sent in at most two batches.

| To rule out $B_2-D=2$ | Raw settings or representatives | Hits | Search |
|---|---:|---:|---|
| Largest capacity at most 8 | 47,018,672 | 0 | [Bound all capacities](LEADER.md#1-bounding-all-capacities) |
| Smaller row total at most 12 | 9,713,119,710 | 0 | [Normalize at a fixed total](LEADER.md#2-bounding-the-smaller-row-total-allowing-arbitrary-capacities) |
| Second capacity at most 6, after the small cases | 48,193,205 | 0 | [Shorten the leading column](LEADER.md#3-bounding-only-the-second-capacity) |

The rows overlap. The last search assumes that the largest capacity and both totals are at least 9. The first two rows cover the missing cases. If all seven trailing capacities are 1, reading the leading column determines each row's multiset. Otherwise their sum plus the fourth capacity is at least 9, as needed for the leader reduction. A zero row total is trivial.

At smaller total 12 alone, there are 43,226,820 normalized capacity vectors, seven with insufficient mass. The remaining vectors give $43,226,813\times10\times13=5,619,485,690$ raw settings. Of the 301,510,257 retained, a fixed list works for 297,414,202 and a second list chosen after seeing the first replies works for the other 4,096,055. The budget in these two tests is $D+1$.

**The joint witness** is $(9,7,7,6,3,2,2,1)$ with row totals 13 and 24 and cutoffs 13 and 19. Its costs are $D=5$ and $B_2=7$. There are 46 passing first rows among 14,536 feasible rows. The [proof](EIGHT.md) works independently of the search. The layer with largest capacity exactly 9 has one hit among 84,066,640 settings.

## The layer at twelve

With largest capacity exactly 12, the search considered **958,387,854** settings. There were **12** hits. Eleven have a cutoff equal to a row total. The [remaining hit](STRICT_EIGHT.md) has both cutoffs strictly below the corresponding totals. It shares the same capacities and first cutoff with one of the eleven.

| Capacities | $R$ | $U$ | $V$ | Pass / feasible | Largest minimum certificate | $D$ | $B_2$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| 12 9 9 7 4 2 2 1 | 16 | 16 | 25 | 49 / 33,160 | 3 | 5 | 7 |
| 12 9 9 7 4 2 2 1 | 17 | 16 | 24 | 305 / 38,452 | 4 | 5 | 7 |

The two-batch gap alone does not determine certificate cost. [All capacity records](data/README.md) and [all witnesses](data/two-extra.csv) can be checked separately.

## Classification when the second capacity is at most eight

Up to exchanging the two rows and permuting columns, all hits in this range have a distinguished row with total $r$ and cutoff $r$. The other row has total $s$ and cutoff $s-5$. Here $r$ need not be the smaller total. The complete description consists of the following six isolated settings and one family.

| Capacities | $r$ | $s$ | $D$ | $B_2$ |
|---|---:|---:|---:|---:|
| 9 7 7 6 3 2 2 1 | 13 | 24 | 5 | 7 |
| 10 8 6 5 3 2 2 1 | 14 | 23 | 5 | 7 |
| 10 8 8 6 3 2 2 1 | 14 | 26 | 5 | 7 |
| 11 8 6 6 4 2 2 1 | 15 | 25 | 5 | 7 |
| 11 8 8 7 3 2 2 1 | 15 | 27 | 5 | 7 |
| 11 8 8 7 4 2 2 1 | 15 | 28 | 5 | 7 |

For the family, $D=4$ and $B_2=6$ exactly on the following parameter range within this classification.

$$
c=(r+s-24,8,6,4,2,2,1,1),\qquad r\ge17,\qquad s=22\ \text{or}\ s\ge24 .
$$

The missing value $s=23$ matters. At that value $D=5$ and $B_2=6$. These family costs follow from [FourExact](formal/FourExact.lean) with $(B,C,D)=(8,6,4)$ in the [family notation](FOUR.md), $t=r-17$ and $z=s-22$.

### Why the finite table describes unbounded inputs

* The [leader grid](data/ranges.csv) through second capacity 8 contains 84 hits among 597,229,610 representatives. The [checker](check_release.py) constructs the predicted records and compares their keys and depths with the [witness table](data/two-extra.csv). There are six isolated records and a $12\times6$ rectangle with $17\le r\le28$ and $s\in\{22,24,25,26,27,28\}$. Six points have $r=s$. Each of those occurs in both threshold orders, so the file contains $6+72+6=84$ rows in this range.
* Write $H=c_2+\cdots+c_8$ and $M=H+c_4$. The reduction replaces each total by its minimum with $M$ and subtracts the removed amount from the leading capacity and the corresponding cutoff. It preserves the tail, both slacks and all costs. None of the recorded cutoffs is at the lower end of its tested interval, since $c_4+\cdots+c_8>5$ in every hit. Thus a redundant smaller cutoff cannot be hidden by the search window.
* In each isolated record both totals are below $M$. Neither could have been shortened. This also explains why the unique hit with second capacity 7 has no larger preimages. In the rectangle $M=28$. Either coordinate at 28 can come from any original total at least 28. A coordinate below 28 is unchanged. These are precisely the two ranges in the displayed formula. A row swap to order the totals in the search is undone by identifying the row with zero slack.

As a counting check, with a largest-capacity limit $N\ge17$ and a second-capacity limit 8, the number of settings up to those symmetries is

$$
6+(N-14)+\binom{N-15}{2}.
$$

There are $N-14$ choices at $s=22$. For $s\ge24$, the nonnegative increments $r-17$ and $s-24$ sum to at most $N-17$. At $N=100$ the formula gives **3,662** settings. This is a consequence of the classification, not an additional grid run.

## Reproduce

From this directory, run `python -B check_release.py --full` to verify the denominators, the rectangle and all 99 published cases across the three overlapping searches. For the negative results, follow [the grid instructions](LEADER.md#cache-checks-and-reproduction) with eight columns. Run `rank_grid.py 8 12`, `total_grid.py 8 R` separately for each integer from 1 through 12, and `leader_grid.py 8 8`. Match the totals with [ranges.csv](data/ranges.csv). Use `--layer` for individual capacity layers after the initial block. Independent replication of the large searches is welcome.
