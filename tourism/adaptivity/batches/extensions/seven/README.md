# Seven columns with positive slack · 七列还剩哪些情况？

**七列如果会让两批提问多花两问，两个门槛合计留下的余量 $B$ 至少是最小容量 $q$ 的两倍，而且严格大于次小容量 $p$。** 这里的余量指某一行的总数减去这一行的达标门槛。这个结论没有容量上限。下面列出推导、有限枚举程序和剩余问题。

## Statement and scope

Fix seven positive integer capacities $c_1\ge\cdots\ge c_7$, with $p=c_6$ and $q=c_7$. A feasible first row $x$ consists of integers between zero and the respective capacities, with sum $R$. The complementary row $y=c-x$ has sum $R'$. The answer is yes if each row's top three entries sum to at least its own inclusive cutoff, $U$ or $V$. The two triples can differ. A query reveals one column. $D$ is the minimum worst-case cost with sequential questions, and $B_2$ is the corresponding minimum with at most two batches.

Write $L=R-U$, $K=R'-V$ and $B=L+K$. Exchange rows if needed so $1\le L\le K$. **For arbitrary capacities, $D\le4$ implies $B_2\le5$ whenever $B<2q$ or $B\le p$.** This also holds when $L=K=q$ and $p>q$. See below for additional sufficient conditions.

The [Lean reduction](../formal/SevenGeneral.lean) isolates the remaining positive, double-strict, $(D,B_2)=(4,6)$ case even if the original capacities are unordered or include zeros. **The additional exclusions on this page use mathematical arguments and finite Python checks.** They have no Lean certificate. Independent review is open. The unrestricted seven-column question remains open.

## Why the two smallest capacities matter

A passing table has a first witnessing triple $X$ and a second witnessing triple $Y$. The total capacity of all omitted positions is at most $B$, since every entry there contributes to one of the two outside sums. When $B<p+q$ the triples must be disjoint. They leave one position $m$ unclaimed. For each possible partition the margins $c(X)-U$ and $c(Y)-V$ sum to $B-c_m$.

The programs work with families of feasible partitions. A necessary test follows carefully chosen replies in a four-question tree. A sufficient test tries to choose a first batch so that, after seeing its replies, there is a pair of positions safe to leave unread. The second batch reads everything else, for a total of five. If one completion passes, every redistribution on that pair must still pass. The papers explain which observations and pairs each program may use.

## Proof map

| Condition | Argument |
|---|---|
| $B<q$ | Every choice of two triples omits at least one position. Passing is impossible. |
| $q\le B\le2q-2$ | Use [majority reports](MAJORITY.md) when $K<q$. Otherwise $1\le L\le B-q\le q-2$ and [unequal slacks](UNBALANCED.md) apply. |
| $B=2q-1$ | Use [the endpoint argument](ENDPOINT.md), with [a separate compression](ENDPOINT_TWO.md) when $p=q=2$. |
| $q\le B<p$ | Only the smallest position can be omitted. Since $p>B\ge2$, [the fixed omitted position argument](CANONICAL.md) applies. |
| $B=p\ge2q$ and $L\ge q$ | [The same argument](CANONICAL.md) applies with $E=0$ for $p\ge3$. For $p=2$, use the $(q,p)=(1,2)$ calculation in [equal_small.py](equal_small.py). |
| $B=p\ge2q$ and $L<q$ | Here $q\ge2$ and $p+q\ge2L+3$. Apply [SPREAD](SPREAD.md) with $E=0$. |
| $L=K=q$, $p>q$ | [Equal slacks at a unique minimum](EQUAL_MIN.md), including the small cases. |

For $p<B<p+q$, put $E=B-p$ and $t=q-E$. The same implication holds in each of these additional ranges.

* If $p\ge3$ and $L\ge q+E$, every passing row has witnesses omitting the smallest position. [Canonical witnesses](CANONICAL.md) also gives a test for this property on individual instances.
* If $L<q$, $t\ge2$ and $p+t\ge2L+3$, use [the first-row report](SPREAD.md).
* For $t=1$, $p>q\ge2$, $L<q$ and $p\ge2L+2$, the [endpoint supplement](SPREAD_ENDPOINT.md) gives the needed replies for the same program.

These conditions are sufficient. A tuple outside them is a candidate for further work. It need not attain a two-question gap. In particular $B\ge p+q$ permits overlapping witness triples and needs additional arguments.

## Run all checks

From this directory, using Python 3.12 and its standard library with assertions enabled, run

~~~sh
python -B verify.py --jobs 3
~~~

[verify.py](verify.py) runs each entry point separately, checks its exit status, the final `exceptions 0` and the expected counts at intermediate stages. Omit `--jobs` to run sequentially. No network access, input data, solver or cached log is needed.

| Entry point | What to compare |
|---|---|
| [majority.py](majority.py) | 207,296 patterns, 15,352 order-compatible, 38 residual, 94 root checks |
| [unbalanced.py](unbalanced.py) | 371 residual patterns, 3,557 choices of loose triples, 692 roots |
| [endpoint.py](endpoint.py) | 207,834 general patterns and 208,051 unit-slack patterns, 43 shifted probes |
| [endpoint_two.py](endpoint_two.py) | 9,900 compressed passing rows across the retained classes |
| [canonical.py](canonical.py) | 1,852 surviving orientations, 118 using the extra order comparison |
| [spread.py](spread.py) | 9,568 patterns, 364 order-compatible, 3,522 choices, 32 tie checks |
| [equal_min.py](equal_min.py) | 207,296 patterns, 1,764 candidates after the relaxed probe, 382 surviving choices |
| [equal_small.py](equal_small.py) | 2,528, 28,400 and 9,388 compressed rows for $(q,p)=(1,2),(2,3),(2,4)$ |

Each row reports a different stage of a finite argument. They overlap and cannot be added. The two helpers are [check_small_slack.py](check_small_slack.py) and [visible.py](visible.py). The proofs rely on the reductions to these finite families. Replaying the code checks the enumerations, while each reduction needs mathematical review.

[Return to the Lean reduction](../SEVEN_PROGRESS.md) · [Bounded numerical searches](../data) · [Discuss a proof step or propose a counterexample](https://github.com/VelVet8418/what-follows/discussions/7)
