# 多加一单位，先多问一次，再少问一次 · A reversible change in query depth

**合成账本。** 八列容量从 $(15,8,6,4,2,2,1,1)$ 开始。第一行总数为 17，最旺三列须达到 17。第二行最旺三列也须达到 17。现在把第一列容量和第二行门槛一起加一，再一起加一。每步都让第二行总数也增加一。逐次提问的最优最坏成本依次为 **4、5、4**，之后一直为 4。只能分两批问时，三次都要 **6** 问。知道整张账后挑选能证明结论的列，最坏只需 **3** 列。

中间一步有 10,462 种填法。在下述策略中，只有 68 种要走到第五问。仅用三张通过的账和 13 个相邻的失败例，就足以证明任何策略都无法把最坏成本降到四问。

## The family and the optima

Use eight positive capacities in decreasing order, with ties allowed. Write $B,C,D$ for three capacities, $K=B+C+D$, and choose integers

$$
D\ge4,\qquad C\ge D+2,\qquad B\ge C+2,\qquad t,z\ge0.
$$

The capacities, first total and inclusive peak thresholds are

$$
c=(K-3+t+z,\ B,\ C,\ D,\ 2,\ 2,\ 1,\ 1),\qquad
R=U=K-1+t,\qquad V=K-1+z.
$$

Every integer allocation $0\le x\le c$ with sum $R$ is possible. Set $y=c-x$, of total $K+4+z$. Require $T_3(x)\ge U$ and $T_3(y)\ge V$, where $T_3$ sums the three largest entries. The two triples may differ. The columns are named A through H. A query returns a whole column at unit cost. See the [common definitions](../../README.md).

| Condition | Worst certificate | Sequential | Two lists | Fixed list | Capacity prefix |
|---|---:|---:|---:|---:|---:|
| $z=0$ | 3 | 4 | 6 | 6 | 6 |
| $z=1$ | 3 | 5 | 6 | 6 | 6 |
| $z\ge2$ | 3 | 4 | 6 | 6 | 6 |

In [FourExact](formal/FourExact.lean), `Transfers.Four.family` proves the last four columns and `three_books` packages three consecutive instances. [EightCert](formal/EightCert.lean) proves the certificate column. Lean uses $B=8+b,C=6+c',D=4+d$ with $b\ge c'\ge d\ge0$. These five parameters are unbounded. The thresholds in the strict test are one below the inclusive values above. In contrast with the [other eight-column family](EIGHT.md), here $U+V=T_5(c)-1$.

## What passes

Put $m=R-x_A$ and $p=x_B+x_C+x_D$. In [FourShapes](formal/FourShapes.lean), `classify` says a row passes exactly in the following cases.

* **All on BCD.** $p=R$.
* **Small remainder.** $p+z\le1$, and either $m\le2$, or $m=3$ with a two on E or F, or $m=4$ with both E and F full.
* **Two medium columns.** For a pair $i,j$ among BCD, $x_i+x_j=m\ge c_i+c_j-1$.
* **One medium and one small column.** For $i$ among BCD and $j$ among EFGH, $x_i+x_j=m\ge c_i+1$.

To see why the list is short, a passing first row has at most three positives. A witnessing triple avoiding A must be BCD in either row, since even $B+C+2<K-1$. When the first witness is BCD, $y_A=c_A$ and two untouched twos suffice. When the second witness is BCD we need $p+z\le1$, and A must leave at most two other positive positions in the first row. With the bounds on EFGH this gives exactly the small-remainder test. In the remaining case both triples use A. The first must place all $m$ on a pair of tail positions. The second must find two tail entries totalling at least $K+1-m$, because $y_A=m+z-2$. Checking the possible pairs gives the last two alternatives. For example, if the first pair is B and a small column, the two untouched capacities C and D suffice precisely when $m\ge B+1$. The formal calculation includes overlapping triples and unused positions.

## An explicit tree

Read A and calculate $m$. Each line below gives the remaining instructions.

| Remainder | More questions and decision |
|---|---|
| $m\le2$ | Read BCD. Accept exactly when $p+z\le1$. |
| $m=3$ | Read EF. At $z=0$ require a two. At $z=1$ also read GH and require a two on EF and a total of three on EFGH. At $z\ge2$ reject. |
| $m=4$ | Read EF and require both twos and $z\le1$. |
| $m\ge5$ in $[c_i+1,c_i+2]$ for $i$ among BCD | Read $i$. If $m-x_i=2$, read EF and require a two. Otherwise read the two other medium columns $j,k$. Accept when $x_j+x_k=m\ge c_j+c_k-1$ or when $x_i=m-1$ and $x_j+x_k=0$. |
| All other $m\ge5$ | Read BCD. Accept exactly the all-on-BCD and two-medium cases above. |

The spacing condition makes the three windows disjoint. Reading ABCDEF always suffices because the only use of G,H is through their sum, fixed by the total. [FourPlan](formal/FourPlan.lean) proves the decision rules and the cost bounds. At some constant nodes one could stop earlier. The table below counts the paths of this specific tree, including the indicated EF reads.

## Why two lists cost six

For each $i$ among BCD and $j$ among EFGH, take the passing row
$$
x_A=R-c_i-1,\qquad x_i=c_i+1-c_j,\qquad x_j=c_j
$$
with zeros elsewhere. These twelve rows suffice. For each possible first set $Q$ of at most five columns there is **one attainable reply** such that, for every triple outside $Q$, a sample row with this reply admits a decision-changing unit transfer inside that triple. The sample row can depend on the triple. Every second list within a total budget of five leaves at least three unread positions. The selected transfer leaves both lists unchanged.

[FourReplies](formal/FourReplies.lean) checks all 219 first sets on the smallest instance. To transport a sample using $i$, put the growth of column $i$ in $x_i$ and the rest of the first-row increase in $x_A$. Apply exactly the same change to its failing neighbor. Each row gains nonnegative entries of total mass equal to the increase of its threshold. A failed inequality cannot become true. The passing samples still meet the last test above. Equal sample replies remain equal on each queried position. [FourGrowth](formal/FourGrowth.lean) proves the transport argument. Repeated queries are included in the lower bound.

The [rank-three inequality](../triple/FORMAL.md) now gives sequential depth at least four. At $z=1$ we need one further argument.

## Why the fifth question is necessary

Fix $x_A=R-3$, $x_E=2$ and put one further unit on F, G or H. From each of the three passing rows form the following failing neighbors. Each two-letter code moves one unit from its first letter to its second.

| Extra unit | Moves |
|---|---|
| F | AC, ED, EH, FB |
| G | AD, AF, EB, EH, GC |
| H | AC, EB, HB, HD |

A nonempty list of opposite pairs defeats depth zero. For depth $d+1$, for **every** proposed next column there must be **some** answer for which the pairs sharing that answer on both sides defeat depth $d$. The 13 pairs pass this test for depth four. [FourExact](formal/FourExact.lean) checks the finite recursion in the kernel and lifts the argument to all parameters. This is a lower bound on every adaptive tree, including ones with different roots.

## Why the certificate cost is three

A general result in [SparseCert](formal/SparseCert.lean) applies to any Boolean decision whose accepting rows have at most $h$ positive entries. Reveal any $h$ positive entries of the given row, or all if fewer exist. In the latter case the sum pins down the row. In the former case a passing completion would have no mass elsewhere, so either the row is pinned down or every completion fails. This costs at most $h$.

If a passing row has $h$ entries of at least two and $h$ empty positions of positive capacity, every shorter list misses one donor and one recipient. Moving a unit between them makes $h+1$ positives. Take the sample $i=$ B and $j=$ E for this family. The [other eight-column family](EIGHT.md) uses its own sample in [EightCert](formal/EightCert.lean).

## Counts and reproduction

These counts use direct integer arithmetic and Python. For $(B,C,D,t)=(8,6,4,0)$ the paths have the following lengths.

| $z$ | Pass | Feasible | 3 reads | 4 reads | 5 reads |
|---:|---:|---:|---:|---:|---:|
| 0 | 69 | 10,455 | 209 | 10,246 | 0 |
| 1 | 55 | 10,462 | 141 | 10,253 | 68 |
| 2 | 36 | 10,463 | 209 | 10,254 | 0 |

At each of these three settings, optimizing the follow-up separately for every first set gives 88 first sets of worst cost six, 167 of cost seven and one of cost eight. There are 256 first sets including the empty and full sets.

For arbitrary allowed $B,C,D$, the number passing is
$$
33+g(z)+h(t),\qquad
(g(0),g(1),g(\ge2))=(33,19,0),\quad
(h(0),h(1),h(\ge2))=(3,1,0).
$$
The medium pairs contribute $3\cdot3=9$, and each single medium contributes three options with each two and one option with each unit, giving another 24. The all-on-BCD case gives $h$. For $z=0$ the small cases with $p=0$ contribute $8+6+1$ and those with $p=1$ contribute $3(4+2)$. For $z=1$ only $p=0$ is possible and $m=1$ gives four additional choices alongside $8+6+1$. These cases are disjoint.

For feasibility start with $36(B+1)(C+1)(D+1)$ tail allocations. Remove those with $m<2-z$, numbering 8, 1 or 0 as $z=0,1$ or larger. Also remove those with $m>R$, equivalently complementary tail mass at most $6-t$. The latter count is the sum of coefficients through degree $6-t$ in $\prod_{i=B}^{H}(1+s+\cdots+s^{c_i})$, zero for $t\ge7$. The script uses inclusion-exclusion. Capping $t$ at 7 and $z$ at 2 therefore preserves the feasible tail allocations and the four pass tests. The reply at A is simply translated.

From this directory run

~~~sh
python -B check_four.py
python -B check_four.py --full
~~~

The default run replays 24 representatives for the smallest medium triple and two cases with large $t,z$. It checks the tree, both adversaries and all five costs by reply projections. The full run also checks 392 settings with $B\le13$ at seven specified $(t,z)$ pairs each. Direct peak sorting gives 19,320 passing rows among 10,869,554 feasible rows across those settings. Some settings overlap the default run. For Lean use [the module order](formal/MODULES.txt) or the [repository verifier](../../../../VERIFY.md). The computations and proofs are AI-assisted. Independent human review remains open.
