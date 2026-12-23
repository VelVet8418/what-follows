# Where the eight-column example came from · 八列例子是怎样找到的

先把每列容量限制在 8 以内，六列到八列都没有出现两问差距。接着限制较小的行总数，允许列容量任意大。最后只限制第二大容量，放开最大的一列。这一轮，第二大容量恰为 7 时，出现了[八列例子](EIGHT.md)。它最大的一列是 9，刚好越过第一轮的范围。

**结论分两层。** 例子本身的四项最优成本已经用 Lean 证明。下面的大范围排查依赖程序计算。两个压缩步骤有 Lean 证明，表格里的枚举次数、没有找到例子的范围以及缓存优化都没有逐项形式化。有限搜索留下的六列问题已由[一般定理](SIX.md)解决。七列仍开放。扩展运行的[分层统计与全部命中](data/)另列，以下保留最初找到八列例子的过程。

The [extended results](EIGHT_LIMITS.md) give three simultaneous minima and classify all hits through second capacity 8. The tables below preserve the earlier discovery runs.

For bounded capacities, see [the optional terminal formulas](TERMINAL.md) for an independent check at the point where the question budget is exhausted. The other two modes retain the original recurrence.

## Common test

All cases are synthetic. Use the [full-column model](../../README.md) and the sum $T_3$ of the three largest entries in each of the two complementary rows. Both thresholds $U,V$ are inclusive. Write $R,S$ for the row totals. Assume positive integer capacities $c_1\ge\cdots\ge c_m$ and positive row totals. A zero total fixes the whole input. Swapping rows allows $R\le S$ at the outset.

The question is whether $B_2\ge D+2$. Here $D$ is the best sequential worst-case depth, $B_2$ allows two lists, $F$ uses a fixed list and $P$ uses a fixed prefix in capacity order. Costs count columns. Depth at most two already fits in two lists. Knowing $m-1$ columns determines the last. Therefore all possible examples satisfy

$$
3\le D\le m-3,\qquad P\ge D+2 .
$$

[The C recurrence](rank_grid.c) computes the mask of thresholds on which a given budget fails. The state stores the still hidden capacities in order, their residual first total and both triples of largest replies so far. Each bit corresponds to one pair of thresholds. At zero budget, a bit is set if compatible completions disagree. One representative per child together with the mixed bits within the children suffices to test disagreement. At positive budget, take a union over feasible answers to a query and an intersection over query choices. Fixed order permits only the next position. Trying one position per equal-capacity block suffices by symmetry.

For each depth $d$ in the displayed range, require failure of the prefix of length $d+1$, success at sequential depth $d$ and failure at $d-1$. These are the **retained** settings. Try all fixed sets of size $d+1$ up to capacity symmetry. For the bits still left, enumerate every first set of size 1 through $d$, every feasible first reply and the second sets filling out budget $d+1$. A bit survives a first set if some one reply defeats all its second sets. Short lists can be padded. Empty first or second lists have already been covered by the fixed sets.

In the tables, **fixed** means that a fixed set suffices at this budget, **follow-up** means only two lists succeed, and **gap** counts failures of both. They partition the retained settings. The raw windows include constant decisions and different thresholds that give the same function. The tables overlap and should not be added together.

## 1. Bounding all capacities

[rank_grid.py](rank_grid.py) tests each sorted vector, all first totals from 1 to half the grand total rounded down, and $1\le U,V\le T_3(c)$. A lower threshold is redundant, a higher one makes passage impossible. There are $\binom{L+m-1}{m}$ vectors with largest capacity at most $L$.

| Columns | Maximum at most | Vectors | Raw | Retained | Fixed | Follow-up | Gap |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 6 | 8 | 1,716 | 8,435,349 | 3,181 | 3,117 | 64 | 0 |
| 7 | 8 | 3,432 | 20,938,301 | 45,097 | 40,940 | 4,157 | 0 |
| 7 | 11 | 19,448 | 291,865,756 | 694,215 | 629,746 | 64,469 | 0 |
| 8 | 8 | 6,435 | 47,018,672 | 136,524 | 121,750 | 14,774 | 0 |

Together with the positive control of maximum capacity 9, the eight-column row gives a computational minimum of 9 for the maximum capacity **at eight columns**. The minimum number of columns without a capacity bound is a separate question.

## 2. Bounding the smaller row total, allowing arbitrary capacities

Fix $r=R>0$ and put $b=c_3$, $b'=\min(b,2r)$. For every capacity $w$ use

$$
w'=\max\{\min(r,w),\min(w-(b-b'),b'+r)\}.
$$

Keep $x$ and $U$ unchanged. Translate $V$ to $V+T_3(c')-T_3(c)$. The first row never needs more than $r$ in a column. For the second row the deficit $T_3(c)-T_3(c-x)$ is unchanged under the replacement. Thus feasible first rows and labels are identical, and each full reply can be reconstructed from its first entry and the public capacity. The order is preserved weakly. [SliceTrim](formal/SliceTrim.lean), [SliceCosts](formal/SliceCosts.lean) and [SliceBound](formal/SliceBound.lean) give the formal reduction and equality of all four optima. The result `Transfers.Capacity.normalized` also allows other peak lengths.

[total_grid.py](total_grid.py) enumerates the new third capacity $1\le b'\le2r$, two sorted leading values in $[b',b'+r]$ and a sorted tail in $[1,b']$. This gives $\binom{r+2}{2}\binom{2r+m-3}{m-2}$ vectors. Discard only grand totals below $r$. **Do not reapply the half-total test** after shrinking the capacities. The smaller row of the original instance need no longer be smaller. Each remaining vector uses $\min(3,r)\le U\le r$ and $T_3(c')-r\le V\le T_3(c')$. For the first interval use integrality and positive total. For the second, taking $r$ units out of a row reduces its peak by at most $r$.

The following counts combine the eight separate runs for $r=1,\ldots,8$. The vector count includes the discarded empty cases.

| Columns | Vectors | Empty | Raw | Retained | Fixed | Follow-up | Gap |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 6 | 319,770 | 3 | 14,241,362 | 169,514 | 169,437 | 77 | 0 |
| 7 | 1,185,228 | 1 | 54,323,778 | 2,414,024 | 2,393,090 | 20,934 | 0 |
| 8 | 3,901,150 | 0 | 182,803,708 | 10,769,648 | 10,612,853 | 156,795 | 0 |
| Total | 5,406,148 | 4 | 251,368,848 | 13,353,186 | 13,175,380 | 177,806 | 0 |

## 3. Bounding only the second capacity

Combine the previous ranges with this one. It remains to consider $R,S\ge9$, $c_1\ge9$ and $c_2\le8$. Fix the tail $c_2,\ldots,c_m$ of sum $H$ and put $b=c_4$, the third largest **in that tail**. Replace each row total by its minimum with $H+b$. For a row whose total falls by $a$, remove $a$ from its first entry and its threshold. Subtract both removed amounts from $c_1$.

Indeed the old first entry is at least the old total minus $H$. After a positive removal it is still at least $b$. At most two other positions can be strictly larger, so the peak drops by exactly the amount removed. Subtracting or restoring the constants gives inverse transformations of rows and of query transcripts. This also covers trees and second lists chosen from earlier answers. See [LeaderReplay](formal/LeaderReplay.lean), [LeaderPeak](formal/LeaderPeak.lean) and `Transfers.Leader.normalized` and `Shorten.optima` in [LeaderBound](formal/LeaderBound.lean).

In this grid the changed leading capacity stays largest. With one removal it is the unchanged row total plus $b$, and with two removals it is $H+2b$. This use of the lower bounds on the totals and the upper bound on the other capacities is important.

For the new row totals $r,s$, [leader_grid.py](leader_grid.py) tests exactly

$$
9\le r\le H+b,\qquad \max(r,H+9-r)\le s\le H+b,\qquad c'_1=r+s-H.
$$

For a row of total $r$, let $L=c_4+\cdots+c_m$. Its top three entries sum to at least $r-L$, by considering the first three capacity positions. Test thresholds from $r-L$ through $r$ and likewise for the second row. The raw count is $(L+1)^2$ per pair. A separate count of row pairs starts with $(N+1)(N+2)/2$ for $N=H+b-9\ge0$, zero otherwise. Subtract $(\lfloor M/2\rfloor+1)(M-\lfloor M/2\rfloor+1)$ for $M=H-10\ge0$ to discard pairs with $c'_1<9$.

| Columns | Second capacity | Tails | Total pairs | Raw | Retained | Fixed | Follow-up | Gap |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 6 | at most 8 | 792 | 125,468 | 25,725,329 | 39,005 | 34,329 | 4,676 | 0 |
| 7 | at most 8 | 1,716 | 401,757 | 141,456,738 | 624,507 | 550,967 | 73,540 | 0 |
| 8 | at most 6 | 792 | 136,356 | 48,193,205 | 132,620 | 112,863 | 19,757 | 0 |
| 8 | exactly 7 | 924 | 276,988 | 134,898,519 | 462,204 | 384,496 | 77,707 | 1 |

The single hit in the last row has $(c,R,U,V,D)=((9,7,7,6,3,2,2,1),13,13,19,5)$. The [separate proof](EIGHT.md) does not require the C program, its caches or completeness of any grid.

## Cache checks and reproduction

The cache stores the complete packed state alongside each mask. A collision can evict a result. Reuse requires matching keys. The bounded-capacity version caches at most seven hidden columns. In the fixed-total grid the second peak is tracked as a deficit against the largest possible sum before any allocations. Partially observed entries are clipped relative to the current third largest and the remaining mass. In the last grid each row is measured down from its own total. Its cache keeps the observed mass outside its current three largest values. The same forced-excess argument can be applied to the largest hidden column using the larger of the next hidden capacity and the third largest reply already seen. Clipping earlier large replies to the new largest hidden capacity leaves the final mass outside the peak unchanged. The discarded excess is removed from both the total and the peak.

These cache optimizations are implementation choices. The latter two programs have a `--plain` mode omitting the clipping. [check_total_grid.py](check_total_grid.py) and [check_leader_grid.py](check_leader_grid.py) compare both cache modes with direct partitions of complete rows, including the eight- and nine-column positives and a one-question control. [Earlier enumerations](CHECKS.md) use Python alone.

Run from this directory with Python 3.10 or later, assertions enabled and a 64-bit little-endian system. The C searches compile [rank_grid.c](rank_grid.c) in a temporary directory with a local C11 compiler. Use `--cc` to select one. On Windows supply Clang with LLD in the same directory. No network, external data or solver is used.

~~~sh
python -B check_eight.py
python -B rank_grid.py 8 9 --compare --controls-only
python -B check_total_grid.py --native --samples 128
python -B check_leader_grid.py --native --samples 128
python -B rank_grid.py 8 8 --jobs 4
python -B rank_grid.py 7 11 --jobs 4
python -B total_grid.py 8 8 --jobs 4
python -B leader_grid.py 8 6 --jobs 4
python -B leader_grid.py 8 7 --layer --jobs 4
~~~

For section 1 substitute the two table entries as arguments. For section 2 run each total 1 through 8 separately for each column count. For section 3 omit `--layer` for an upper bound and use it for a single value. `--details FILE` on the first and third drivers creates new JSON lines output, one record per capacity vector or tail. On the last driver `--shards N --index J` partitions the ordered tails by zero-based index modulo $N$. The optional `--power` sets the base-two logarithm of slots per worker. A larger cache uses more memory. Workloads differ substantially across equal-size shards. Independent human reproduction remains open.
