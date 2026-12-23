# Seven columns with positive slack · 七列还剩哪些情况？

**七列若有两问差距，两行的合计余量必须严格大于最小和次小容量之和。** 例如最小的两列是 3 和 5，两行合计至少要比各自门槛多 9。这里的排除结论依赖数学推导和有限程序检查。超过这个界的情况仍然开放。

## Statement and scope

Fix seven positive integer capacities $c_1\ge\cdots\ge c_7$, with $p=c_6$ and $q=c_7$. A feasible first row $x$ consists of integers between zero and the respective capacities, with sum $R$. The complementary row $y=c-x$ has sum $R'$. The answer is yes if each row's top three entries sum to at least its own inclusive cutoff, $U$ or $V$. The two triples can differ. A query reveals one column. $D$ is the minimum worst-case cost with sequential questions, and $B_2$ is the corresponding minimum with at most two batches.

Write $L=R-U$, $K=R'-V$ and $B=L+K$. Exchange rows if needed so $1\le L\le K$. **For arbitrary positive capacities with $1\le L\le K$, if $B\le p+q$ then $D\le4$ implies $B_2\le5$.** Combining this with the general reduction, a two-query loss requires $B\ge p+q+1$.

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
| $B<p+q$, $L<q$, $p>q$ and $U\le3L+3$ | [Small first threshold](LOWTOTAL.md) allows at most one hard second witness. |
| $B<p+q$, $L<q$, $p>q$ and $U\ge3L+4$ | [A reply depending on the first observed member](DYNAMIC.md) permits the case with a single high report. |
| $B<p+q$, $2\le q\le L\le K$, $p\ge q+2$ | [Projection onto six positions](UPPER.md) handles both large thresholds. Its last section reduces a smaller threshold to [the low-threshold proof](LOWTOTAL.md). |
| $L=K=p=q$ | [Equal slacks at a repeated minimum](BALANCED.md) removes shared witnesses or checks the small cases directly. |
| $B=2q$, $p=q$, $4\le L<q$ | [Unequal slacks at the overlap boundary](ASYMMETRIC.md) uses the same probes with different reports. |
| $B=2q$, $p=q$, $L=3<q$ | [The three-unit case](THREE.md) modifies the probe and treats a four-unit minimum separately. |

## Cases on the first overlap boundary

In this table $B=p+q$. The previous table includes the repeated minimum for $L\ge3$ or $L=q$.

| Condition | Argument |
|---|---|
| $p=q$, $L=1$ or $2$, $L<q$ | Use [one unit](ONE.md) for $q\ge4$ or [two units](TWO.md) for $q\ge6$. The [five smaller pairs](FINITE.md) are covered by coding the large capacities, with no bound on their actual sizes. |
| $p>q$, $q\ge3$, $q\le L\le K<2q$ | [Strict intersections](STRICT_INTERSECTION.md) and the [ordinary projection](EDGE.md). [Small margins](SMALL.md) treats the six residual triples of parameters. |
| $p>q$, $q\ge3$, $q\le L$ and $K\ge2q$ | [A possible endpoint intersection](LARGE.md) imposes a specific set of queries. |
| $p>q=2$, $L\ge2$ | [The two-unit minimum](BOUNDARY_LOW.md) treats $p=3$ and $p\ge4$. |
| $p>q=1$, $L\ge2$ | [Both slacks at least three](UNIT_BOUND.md), [smaller slack two](UNIT_SHORT.md), [both slacks two](UNIT_PAIR.md). |
| $q=L=1$, $p=K\ge3$ | [One unit in both roles](ONE_SLACK.md) resolves the two exceptional patterns with a direct plan. |
| $p>q>L\ge4$ | [Large separation](SHORT.md) provides the family check. [A modified reply](CHARGE.md) extends it to every $q>L$. |
| $q=L=1$, $p=K=2$ | [The last unit case](LAST_UNIT.md) gives an extra charge and tests the crossings with both tied members. |
| $p>q>L=1$ | [One unit below both minima](SHORT_ONE.md) combines the unit-minimum records with a probe on additional disjoint witnesses. |
| $p>q>L=2$ | [Two units below both minima](SHORT_TWO.md) adds a separate analysis of the interior intersections. |
| $p>q>L=3$ | [Three-unit mixed leaves](THREE_SHORT.md) changes the last stage of the preceding argument. |

**How the cases fit together.** Suppose $B<p+q$. For $q=1$ this gives $B\le p$. If $p=q$ we have $B<2q$. For $p>q$ the small-slack arguments cover $L<q$. If $L\ge q$ and $p=q+1$, both slacks must equal $q$. The remaining case $p\ge q+2$ is exactly the range of [UPPER](UPPER.md) with its final extension.

When $B=p+q$, two intersecting witnessing triples must omit exactly two positions with capacities $p,q$. The two outside sums then exhaust their budgets on those positions. This forces one shared position and two exclusive positions in each triple. Those restrictions are the starting point for the second table. Cases with $B>p+q$ lie beyond the combined result.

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
| [lowtotal.py](lowtotal.py) | 352 ideals, 7 surviving all-easy families and 12 with a single hard triple |
| [dynamic.py](dynamic.py) | 9,568 patterns, 3,470 residual, 364 order-compatible, 32 tie checks |
| [equal_small.py](equal_small.py) | 2,528, 28,400 and 9,388 compressed rows for $(q,p)=(1,2),(2,3),(2,4)$ |
| [upper.py](upper.py) | 1,376 families, 933 preliminary survivors, 23,630 orientations, 10 root cases and 20 roots |
| [balanced.py](balanced.py) | 1,979 order-compatible families, 406 potential choices, 185 surviving the second relaxation, 192 rooted choices |
| [balanced_mix.py](balanced_mix.py) | 7,863 asked-marker tests, 1,751 hidden-marker tests and six larger-capacity tests |
| [balanced_tiny.py](balanced_tiny.py) | 252 tails at $q=1$ and 462 at $q=2$ |
| [balanced_three.py](balanced_three.py) | 85 supplemental tails at $q=3$ |
| [fast_small.py](fast_small.py) | 252, 210 and 120 tails for $q=3,4,5$ |
| [asymmetric.py](asymmetric.py) | 2,321 family and suffix choices, 107 potential cases and 234 rooted choices |
| [asymmetric_mix.py](asymmetric_mix.py) | 36 asked-marker, 66 hidden-marker and six increased-capacity tests |
| [three_mix.py](three_mix.py) | 54 double-X, nine double-Y, six hidden-marker and seven increased-capacity tests |
| [three_clip.py](three_clip.py) | 28 tails, including 279,395 rows for the 21 tails without a large position |
| [one.py](one.py) | 4,560 ordered patterns and 14 rooted cases |
| [two.py](two.py) | 4,560 ordered patterns and three final plan checks |
| [finite.py](finite.py) | 5,335 tails and 2,571,819 retained coded rows across five pairs |
| [crossvalid.py](crossvalid.py) | 15 tails checked against the alternate construction |
| [edge.py](edge.py) and [large.py](large.py) | 23,630 orientations and 1,738 plans in each check |
| [small.py](small.py) | 93 charge and margin cases |
| [boundary_low.py](boundary_low.py) and [unit_pair.py](unit_pair.py) | three possible roots and 44 mixed leaf configurations in each check |
| [unit_bound.py](unit_bound.py) | 7,684 oriented families, 8,110 canonical plans, 16 center and 10 top cases |
| [unit_short.py](unit_short.py) | three possible roots and three ordinary families |
| [one_slack.py](one_slack.py) | 10,067 inputs, 365 survivors and two special cases |
| [last_unit.py](last_unit.py) | 10,067 inputs, 346 survivors and two special cases |
| [short_one.py](short_one.py) | 3,916 inputs, 337 retained, ten final patterns and 81 states |
| [small_one.py](small_one.py) | 462 sorted tails, 70,920 retained coded rows |
| [short_two.py](short_two.py) | 171 asked-marker and 57 hidden-marker checks, 11 suffix patterns including three interior cases |
| [short.py](short.py) | 2,332 projections, 3,318 expanded families and 10 root cases |
| [three.py](three.py) | 171 asked-marker, 57 hidden-marker and 17 increased-capacity checks |

Each row reports a different stage of a finite argument. They overlap and cannot be added. The four helpers are [check_small_slack.py](check_small_slack.py), [visible.py](visible.py), [fast_clip.py](fast_clip.py) and [opspec.py](opspec.py). The proofs rely on the reductions to these finite families. Replaying the code checks the enumerations, while each reduction needs mathematical review.

### Supplementary sample checks

Run `python -B verify.py --regression --jobs 3` for four additional checks on numerical examples. These do not establish the unbounded implications.

* [short_one_sample.py](short_one_sample.py) compares coded safe pairs with 1,241,634 directed transfers on 196,454 passing rows, including 41,506 with a first entry of at least two in the smallest column.
* [row_transfers.py](row_transfers.py) checks 1,905,881 directed unit moves over 278,758 generated passing rows, including 2,005 deliberately shared cases. Cases may repeat.
* [numeric.py](numeric.py) exercises 537,918 parameter choices in the mixed cases of [SHORT](SHORT.md).
* [charged.py](charged.py) exercises 149,110 charged baselines. The [discussion of the 167 cases](CHARGE.md) explains when the repeated-X check needs larger actual capacities.

[Return to the Lean reduction](../SEVEN_PROGRESS.md) · [Bounded numerical searches](../data) · [Discuss a proof step or propose a counterexample](https://github.com/VelVet8418/what-follows/discussions/7)
