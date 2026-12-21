# 九列，五问，两封信 · Nine columns and two letters

**合成账本。** 两组分别有 11 和 17 间夜。每列两组之和已知，从 A 到 I 依次是 `6 5 5 3 3 2 2 1 1`。两组各取自己最旺的三列，第一组至少 11、第二组至少 12，才算达标。每问一列，就知道两组在这一列的数。要保证每种可能的账本都判对，逐问只要五问。若店主只回两封信，最坏得问七列，和一次写好清单一样。

第一问选 A。若 A 为正，余下四问选 D、E、F、G。若 A 为零，先问 B、C。两项相加等于 9，就问 F、G，否则问 D、E。下表给出每条路的判定规则，字母指第一组的数字。

**Synthetic ledger.** Let the first row be a nonnegative integer vector $x$ of sum 11 bounded by the column totals $c=(6,5,5,3,3,2,2,1,1)$. The other row $c-x$ sums to 17. The largest three entries of each row must sum to at least 11 and 12 respectively. The triples can differ. Each query reveals one entire column. The objective is deterministic worst-case cost over all feasible ledgers. The inclusive thresholds correspond to strict caps 10 and 11.

| Route · 路线 | Read · 读哪几列 | Pass exactly when · 达标条件 | Feasible rows |
|---|---|---|---:|
| $A=0$, $B+C=9$ | ABCFG | $B+C+F=11$ or $B+C+G=11$ | 38 |
| $A=0$, $B+C\ne9$ | ABCDE | $B+D+E=11$ or $C+D+E=11$ or both $B+C=10$ and $D+E=0$ | 2,466 |
| $A>0$ | ADEFG | A plus one of DE, DF, DG, EF, EG sums to 11 | 8,730 |

## Why the five questions work

Two witnessing triples cannot overlap. Their combined demand of 23 would have to fit in at most five columns, whose capacities sum to at most 22. The first triple uses the entire first row. Its support therefore fits in that triple, and two columns alone cannot suffice for a passing row. Indeed the only possible two-column support reaching 11 would use A and B or A and C, leaving at most $5+3+3=11$ for the other triple.

List the triples with capacity at least 11 whose complement contains a triple of capacity at least 12. They are
`BCF BCG BCH BCI BDE CDE ADE ADF ADG AEF AEG`.
Any such triple containing the whole first row works. When $B+C=10$, the one unit outside B and C can sit in F, G, H or I if $A=D=E=0$. This is why the second route need not read its location. The other cases follow by substituting the capacities. Reading ABCDEFG in advance covers all three routes.

## Why two letters need seven questions

Fix the first set $S$ of size at most six. Choose **one attainable reply** on $S$ before any follow-up is chosen. For each triple outside $S$, there must be a passing row giving that reply and a move of one unit within the triple that changes it to a failing row. The passing row may depend on the triple. The first reply stays the same.

The [checker](../../extensions/check_nine.py) verifies this condition for all 466 such first sets. Any continuation within six questions leaves at least three positions unseen. The pair for those three positions agrees on both letters. Even allowing repeated questions cannot help. Together with the [three-peak upper bound](../FORMAL.md) $B_2\le D+2$, this gives $D\ge5$. The routes above attain $D=5$ and $B_2=F=P=7$.

## 复算 · Reproduce

Run at the repository root with Python 3.10+ and assertions enabled.

```sh
python -B tourism/adaptivity/batches/extensions/check_nine.py
```

The [projection solver](../../../../../notes/sharp/check_sharp.py) finds $C_{\max}=3$ and costs $(D,B_2,F,P)=(5,7,7,7)$. Of all 512 possible first sets, 207 have optimal total cost 7, 304 cost 8 and one costs 9. ABCDEFG is the only sufficient fixed set of size seven. [Reply partitions](../../extensions/check_partitions.py) check the labels, prefix, depth and batch budgets separately. The [transfer search](../../extensions/search_two.py) also checks budgets six and seven. All 11,234 rows are tested against the proposed tree, including the 17 that pass.

## Lean 4.37.1

[`Transfers.Nine.nine_columns`](NineExact.lean) proves $D=5$ and $B_2=F=P=7$ in the shared model. [`Transfers.Nine.sharp_from_nine`](NineExact.lean) combines this witness with [the family from ten on](../lower/FORMAL.md) to prove that the **least uniform allowance is two at every size $m\ge9$** for positive capacities and rank three in each row. This theorem gives no minimum dimension.

1. [NineSupports](NineSupports.lean) uses sorted triples and a capacity bound on their union to characterize passing rows by the eleven triples.
2. [NinePlan](NinePlan.lean) checks the tree, its path length, and the fixed seven-column plan on every feasible row.
3. [NineReplies](NineReplies.lean) checks the feasibility and verdict of the 17 supplied witnesses and reduces the finite coverage statement in the Lean kernel. The proof needs only a sufficient sample of passing rows.
4. [NineExact](NineExact.lean) covers arbitrary lists, including repeats, by reducing the first list to a subset and selecting a triple missed by both lists. One move of a unit gives opposite verdicts on the same two transcripts. The sharp rank-three bound supplies the sequential lower bound.

Run `python -B tools/check.py --track proofs --proofs-only` at the repository root. For a targeted build use the [lower-bound list](../lower/MODULES.txt), then the [four additional modules](MODULES.txt) in order. The counts of feasible and passing rows, $C_{\max}$, the cost histogram and uniqueness of the optimal fixed set above come from Python.

Lean 已核验九列的四项最优成本，以及两组各取最旺三列时，从九列起每个规模的最大两批额外成本都恰为两问。可行表与达标表总数、最短证据的最坏成本、首批成本分布及固定清单的唯一性由 Python 复算。最小列数仍待确定。欢迎在[原讨论](https://github.com/VelVet8418/what-follows/discussions/7)提交更小的例子、排除证明或独立复算。

This AI-assisted finite calculation supplements the [ten-column working paper](../../../../../notes/sharp/). Removing one of H and I keeps $D=5$ and $F=7$ but gives $B_2=6$. The [generalization](../../gap/TWO_GATES.md) varies the number of unit columns at every common rank from three on. A second [Lean proof](../../gap/gates/GatesExamples.lean) obtains this nine-column result by substitution into the general cost theorem. The [capacity grids](../../extensions/CHECKS.md#searching-for-a-two-question-loss) have finite limits. A smaller example may exist. Independent human replication is open.
