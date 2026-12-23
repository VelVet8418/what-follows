# When can two questions share a round? · 哪些问题必须逐次问？

**九列的分界在 8。** 只看两行都以最大的三个数之和判定是否达标的合成账本。最大列容量不超过 7 时，检查了 29,330,686 组参数，没有一本既恰需七问、又必须分七轮。放宽到 8，出现了四组。再放宽到 9，又找到八组。全部十二组都可以先问第七列，其中只有两组也允许先问第八列。

[993 settings and optima](data/round-witnesses.csv) · [19 search layers](data/round-grids.csv) · [Replay in Python](check_round_data.py) · [Five instances checked in Lean](ROUNDS.md)

## The smallest possible maximum capacity

Choose sorted positive integer capacities $c_1\ge\cdots\ge c_m$. A first row $x$ has sum $R$ and $0\le x_i\le c_i$. The other row is $c-x$. Both rows must meet their respective inclusive top-three cutoffs $U,V$. A question reveals one $x_i$. In each round, choose the whole list before seeing its replies. Write $D$ for optimal worst-case cost, $B_k$ for the optimum under at most $k$ rounds and $A$ for the least $k$ with $B_k=D$.

For the event $A=D=m-2$, we find the following minimum values of $c_1$ by exhaustive finite search. Each positive example was replayed by direct enumeration. The corresponding lower bounds on $c_1$ rely on the search code. The [Lean result](formal/RoundSharp.lean) concerns the minimum **column count** at fixed cost for the five examples.

| Columns $m$ | Cost and rounds | Last capacity tested | Settings through that capacity | Hits | Minimum $c_1$ |
|---:|---:|---:|---:|---:|---:|
| 6 | 4 | 6 | 1,025,433 | 13 | **5** |
| 7 | 5 | 6 | 2,173,557 | 4 | **6** |
| 8 | 6 | 8 | 47,018,672 | 32 | **6** |
| 9 | 7 | 9 | 289,166,592 | 12 | **8** |
| 10 | 8 | 7 | 53,674,472 | 0 | **≥8 if attainable** |

Every diagonal hit has $B_1=\cdots=B_{D-1}=D+1$ since any $m-1$ entries determine the last one. The [ten-column question](https://github.com/VelVet8418/what-follows/discussions/11) remains open. The 12 nine-column hits through capacity 9 occupy just six capacity vectors. Only the first four rows occur through capacity 8. Letters denote the displayed positions, starting at A.

| Capacities | $R$ | $U$ | $V$ | Pass | Feasible | Optimal first questions |
|---|---:|---:|---:|---:|---:|---|
| 8 8 7 6 5 5 3 3 2 | 17 | 14 | 21 | 2,651 | 292,673 | G, H |
| 8 8 7 6 5 5 4 3 2 | 15 | 14 | 21 | 862 | 206,032 | G |
| 8 8 7 6 5 5 4 3 2 | 16 | 14 | 21 | 2,078 | 266,020 | G |
| 8 8 7 6 5 5 4 3 2 | 17 | 14 | 21 | 3,568 | 332,115 | G |
| 9 9 8 7 6 6 3 3 2 | 19 | 16 | 24 | 3,504 | 543,081 | G, H |
| 9 9 8 7 6 6 4 3 2 | 17 | 16 | 24 | 989 | 403,794 | G |
| 9 9 8 7 6 6 4 3 2 | 18 | 16 | 24 | 2,458 | 507,642 | G |
| 9 9 8 7 6 6 4 3 2 | 19 | 16 | 24 | 4,388 | 621,177 | G |
| 9 9 8 7 6 6 5 3 2 | 17 | 16 | 24 | 1,222 | 435,091 | G |
| 9 9 8 7 6 6 5 3 2 | 18 | 16 | 24 | 3,116 | 551,563 | G |
| 9 9 8 7 6 6 5 3 2 | 19 | 16 | 24 | 5,733 | 680,702 | G |
| 9 9 8 7 6 6 5 4 3 | 18 | 17 | 24 | 895 | 741,955 | G |

## How many rounds are needed to match the sequential optimum?

The second scan fixes $c_1\le6$ and varies the number of rounds. In 15,057,194 settings, 951 needed at least four rounds to attain $D$. The counts are nested within each row.

| Columns | Settings | $A>3$ | $A>4$ | $A>5$ | $A>6$ |
|---:|---:|---:|---:|---:|---:|
| 6 | 1,025,433 | 13 | 0 | 0 | 0 |
| 7 | 2,173,557 | 105 | 4 | 0 | 0 |
| 8 | 4,218,425 | 321 | 32 | 2 | 0 |
| 9 | 7,639,779 | 512 | 65 | 6 | 0 |

**Overlap matters.** The 15,057,194 settings are already in the 393,058,726-setting diagonal search. Of its 61 hits, 19 occur among the 951. The union therefore contains **993** distinct $(c,R,U,V)$, on 420 capacity vectors and 875 pairs $(c,R)$. Across this union, 850 require four rounds, 93 require five, 38 require six and 12 require seven. Exactly 111 require $A=D$, including 61 with $D=m-2$. Only 52 have a unique optimal first question. Aggregating enumerated rows over settings gives 929,068 passing out of 41,073,100 feasible setting–row pairs. The same row can appear at multiple cutoffs.

The two searches have different goals outside $c_1\le6$. No count for all $A>3$ is claimed there. Settings are synthetic parameter tuples, not statistically independent observations. Swapped thresholds remain separate when row totals coincide.

## Coverage and algorithms

Let $T=\sum_i c_i$ and $M=c_1+c_2+c_3$. Per vector, enumerate $1\le R\le\lfloor T/2\rfloor$ and $1\le U,V\le M$. Swapping the rows allows the smaller total first. Zero row totals force a unique table. At positive totals a cutoff below one is equivalent to one, and a cutoff above $M$ makes the answer constant. Permuting columns preserves costs and reorders the possible first queries. Thus these restrictions preserve every nonconstant case of interest. Raw counts include settings eliminated before recursive testing.

* In [round_grid.c](round_grid.c), one bit represents a pair of thresholds. For a fixed list the losing set is the union over replies. For a choice among lists it is the intersection over lists. [rank_grid.c](rank_grid.c) tracks remaining capacities, the residual first total and both observed top threes. Cache hits require a complete key match. Eviction only triggers recomputation.
* The `rounds` layers test $4\le D\le m-2$. Any cheaper tree fits in three rounds. If $D=m-1$, a single fixed list already suffices. `prefix` counts the settings in this depth range where the displayed first $D$ positions fail, and `fixed` counts those where every fixed list of that length fails. `two` through `six` count the corresponding failures for those round limits. Settings with $c_{D+1}=1$ need no search because the unseen unit columns have a known multiset in each row.
* Any strategy costing at most $d$ in at most $a\le d$ rounds can be padded and its lists split to use exactly $d$ questions and $a$ nonempty lists along each path. Ignore extra replies and reuse the original decision. The first list therefore has size at most $d-a+1$. Queries of equal capacity are interchangeable before they are asked.
* The `diagonal` layers test $d=m-2$ directly. Winning with $d$ singletons while losing with $d-1$ lists proves $A=D=d$. A cheaper sequential tree would fit in $d-1$ lists. Empty CSV fields are unmeasured. Both scans found the identical diagonal hit sets in their overlap.
* For ten columns with maximum seven we used the [targeted variant](focus_grid.h) on 5,005 vectors covering 40,583,284 settings. We also used it for part of the nine-column layer with maximum nine. That layer contains 12,870 vectors covering 191,620,448 settings. First remove every pair of cutoffs for which the displayed prefix of length $m-2$ works. For each remaining pair, with $n$ positions unread, test a budget of $n-2$ questions. The unrestricted recursion permits $n-2$ rounds. The restricted one permits $n-3$. At zero rounds test whether both labels remain possible. A restricted strategy can start with a singleton followed by a restricted continuation, or a pair followed by an unrestricted continuation. Both members of any successful pair must work as unrestricted singletons, in either order. This follows by reading the pair sequentially and ignoring its first answer until the second arrives.
* The targeted cache compares the remaining capacities, residual total, two observed triples, both cutoffs and round mode. A branch is constant if a row cannot attain its cutoff even under the best split, or both observed triples already meet their cutoffs. To bound a final triple with $j$ new entries, add the largest $3-j$ observed entries to the smaller of the residual total and the largest $j$ remaining capacities summed together. Take the maximum over $j=0,1,2,3$.
* [Direct replay](check_rounds.py) generates labelled rows, groups them by actual replies and counts all completions to identify groups with both answers. For every witness it checks a win with $(D,A)$ and a loss with $(D,A-1)$. When $A<D$, it also checks a loss at sequential depth $D-1$. The `roots` field lists **all** optimal sequential first questions. It does not prescribe a first batch for $A$ rounds.

## Reproduce from this directory

Python 3.10+ with assertions enabled is sufficient for the data checks. The first command reconstructs every layer denominator, checks overlap and counts, and directly replays one instance. The next two replay 61 or 993. Worker processes trade memory for time.

~~~sh
python -B check_round_data.py
python -B check_round_data.py --extreme --jobs 2
python -B check_round_data.py --full --jobs 4
~~~

To rerun the search, use 64-bit little-endian Python and a C11 compiler. On Windows pass `--cc` with the path to Clang and keep LLD next to it. Each output file must be new. The examples below run a cross-check and reconstruct three layers.

~~~sh
python -B check_round_grid.py --samples 12
python -B round_grid.py 6 5 --jobs 2 --details q65.jsonl
python -B diagonal.py 6 6 --jobs 2 --details d66.jsonl
python -B diagonal.py 9 9 --layer --targeted --jobs 4 --details d99.jsonl
~~~

For each row of [round-grids.csv](data/round-grids.csv), use `round_grid.py` for `rounds` or `diagonal.py` for `diagonal`. Pass `m upper`, adding `--layer` when `lower=upper`. Compare the final totals and the emitted hits to the two CSV files. Both diagonal algorithms produce the same record format. `--start i --end j` restricts the vector list to zero-based indices $i$ through $j-1$. Concatenate disjoint ranges in index order. The largest layers are expensive. The direct replays check positives and the consistency of the reported coverage. Confirming absence of further hits requires rerunning the corresponding search.

[The cross-check](check_round_grid.py) uses two cache sizes, 48 sampled capacity vectors and four positive controls. The default sample compares 47,714 threshold settings across 129,798 enumerated rows and 5,077 labelings with an independent partition algorithm. It checks both diagonal algorithms at two targeted cache sizes, with additional controls at 10–12 columns. In a separate comparison, the two implementations agreed on **1,267** vectors from the earlier layers, representing 3,352,577 settings and all 53 diagonal hits known at the time. This comparison was a sample, not a second complete search.
