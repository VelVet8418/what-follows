# Check one capacity vector · 从一行容量复算

七列容量上限由 14 放宽到 15，新增 38,760 个容量向量，覆盖 **1,926,548,654** 组参数。初筛保留 4,748,123 组，其中 4,292,233 组用固定清单就能把额外提问控制在一次以内。另有 455,890 组必须根据第一批回答来选第二批，才能达到这个目标。没有一组必须多问两次。

| One row in the files | Raw | Retained | Fixed works | Needs a second list | Two extra |
|---|---:|---:|---:|---:|---:|
| [15 15 15 13 8 8 8](c7-15.csv) | 83,025 | 420 | 264 | 156 | 0 |
| [9 7 7 6 3 2 2 1](c8-9.csv) | 9,522 | 52 | 35 | 16 | 1 |
| [12 9 9 7 4 2 2 1](c8-12.csv) | 20,700 | 94 | 76 | 16 | 2 |

The second row has exactly one hit, at $R=13,U=13,V=19$. Its [Lean proof](../../formal/EightExact.lean) and [direct replay](../../check_release.py) are separate from the layer search. The third row has [two different hits](../../EIGHT_LIMITS.md#the-layer-at-twelve) with different certificate costs. All three rows also pass direct re-evaluation with the reference C recurrence.

## Files

These are the per-vector counts for the `capacity` axis of [ranges.csv](../ranges.csv). Every row fixes a sorted positive vector $c$. Files are named by dimension and upper limit. A range of maxima includes its endpoints. The records are ordered by increasing maximum and then by decreasing lexicographic order of the remaining capacities.

| Columns | Range of maxima | Further single layers |
|---:|---|---|
| 6 | [1–15](c6-15.csv) | |
| 7 | [1–8](c7-8.csv) | [9](c7-9.csv) · [10](c7-10.csv) · [11](c7-11.csv) · [12](c7-12.csv) · [13](c7-13.csv) · [14](c7-14.csv) · [15](c7-15.csv) |
| 8 | [1–8](c8-8.csv) | [9](c8-9.csv) · [10](c8-10.csv) · [11](c8-11.csv) · [12](c8-12.csv) |

Write $D$ for the sequential worst-case optimum, $F$ for a fixed list and $P$ for a prefix in the displayed order. Two lists have optimum $B_2$. Each question reveals one whole column. Both rows test the sum of their three largest entries against their respective inclusive cutoffs.

* `raw` counts all tuples $(R,U,V)$ with $1\le R\le\lfloor\sum c_i/2\rfloor$ and $1\le U,V\le c_1+c_2+c_3$. Equal row totals retain both orders of the cutoffs. Different tuples can specify the same decision problem.
* `settings` counts the tuples passing $3\le D\le m-3$ and $P\ge D+2$. Only these can be hits.
* `fixed` counts retained tuples with $F\le D+1$. In `follow` we have $F>D+1$ and $B_2\le D+1$. In `hits` even two batches need at least $D+2$ questions. The [general bound](../../../triple/FORMAL.md) makes this an equality.
* Thus `settings = fixed + follow + hits`. The [witness table](../two-extra.csv) identifies the hits by parameters. The other two axes of the search use different representatives. Do not add their counts to these totals.

## Reproduce

Run in [the extensions folder](../../) with Python 3.10+ and assertions enabled. The first command needs only the standard library. It enumerates every vector, checks the raw denominators and per-row arithmetic, totals every layer and matches the hits to the witness table. Recomputing negative classifications needs the game solver. The remaining commands require a C11 compiler. Use `--cc` to select one.

~~~sh
python -B check_capacity.py
python -B check_capacity.py --vector 9 7 7 6 3 2 2 1
python -B check_capacity.py --vector 12 9 9 7 4 2 2 1
python -B check_capacity.py --vector 15 15 15 13 8 8 8
python -B check_capacity.py --layer 7 15 --sample 64 --jobs 2
~~~

The sample includes a vector maximizing `follow` and then selects by the digest of the capacities. The two following commands rerun an entire large layer and check all records against the published table. Use a fresh output path. Omit `--layer` in the first command for a file starting at maximum 1.

~~~sh
python -B rank_grid.py 7 15 --layer --jobs 4 --details c7-15.jsonl
python -B check_capacity.py --layer 7 15 --details c7-15.jsonl
~~~

**Eight columns at maximum 12.** The 31,824 vectors contribute 958,387,854 raw settings and 3,153,973 retained. Of these, 2,813,412 have a fixed-list solution within one extra question and 340,549 need a second list within that budget. The other **12** require two extra questions. The first 2,675 vectors used the original recurrence. The middle segment started three records before that boundary and ended before index 21,000, counting from zero. The final segment supplied the last 10,824 records. Repeated rows agreed byte for byte. Every hit was checked by separate direct replay.

**Computation record.** For the layer at seven columns and maximum 15, the reference search produced the first 14,793 records. A faster build produced 23,970 records, starting three records before that boundary. Those records were compared byte for byte and counted once. The faster build evaluates terminal states with two or three unknown entries by computing their extrema and checking simultaneous feasibility. The [reference C solver](../../rank_grid.c) instead enumerates the terminal replies. Only the bounded-capacity search used this change. [The optional implementation and test protocol](../../TERMINAL.md) explain the joint cutoff calculations. To try the direct formulas add `--terminal` to `rank_grid.py`, or to `check_capacity.py` when using `--vector` or `--sample`. Both commands keep the original recurrence by default. The tables are outputs of computation and require independent verification.
