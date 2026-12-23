# When do the three positive positions decide everything? · 哪三列有正数？

**两组都取最旺三列，门槛含等号。** 设第一组总数和门槛都等于 $R$，第二组门槛为 $V$。如果容量最大的五列加起来仍不到 $R+V$，那么在至多八列的账本里，两批问比逐次问至多多问一列。这个范围对容量和总数都没有上限。交换两组后也一样。

为什么只看位置就够了？第一组通过时，所有正数都挤在三列里。若第二组达标用的三列与它们有交集，两个门槛就得靠至多五列来满足，与假设矛盾。所以，先看这三列能不能装下第一组总数，再看余下的列能不能让第二组过线，就知道这三列能不能成为一张通过表的正数位置。具体怎么在这三列里分配，不再影响结论。

**证据范围。** 这是书面归约和有限计算合在一起的结论。Lean 已证明归约中逐问树的必要条件、两批方案的充分条件，以及如何从一个有限蕴含推出成本界。两个 Python 程序核对了六至八列的有限蕴含。三元组目录的覆盖论证和程序执行结果没有在 Lean 中逐项验证。九列首次可在**这个子类内**多花两问。改成[恰好相等](EIGHT.md)，八列已经能多花两问。

## Model and result

Take $m>3$ positive integer capacities $c_1\ge\cdots\ge c_m$. Each integer vector $0\le x\le c$ with sum $R$ is feasible. Write $y=c-x$. A query returns the whole split of one column. The two tests use the sums of the three largest entries, with inclusive thresholds. Let $D$ be the optimal deterministic worst-case sequential cost and $B_2$ the optimal cost of a first list and a single follow-up chosen after its replies. Both lists can be empty. Repeated queries count and can be dropped.

For $6\le m\le8$ the following implication uses **no bound on the sizes of the integers**.

$$
U=R,\qquad R+V>T_5(c)
\quad\Longrightarrow\quad B_2\le D+1.
$$

For $m\le5$ the conclusion always holds. Depth at most two fits in two batches, and $m-1$ queries suffice if $D\ge3$. This same observation reduces all possible exceptions to $3\le D\le m-3$.

The two synthetic [examples related by deletion](../gap/gates/GatesExamples.lean) both have $R=U=11$, $V=12$ and $T_5(c)=22$. Their respective losses are one and two, with [Lean proofs of all four costs](../gap/gates/GatesExamples.lean). This makes nine the first dimension for a loss of two under the displayed restrictions. The strict inequality matters for the reduction. At $R+V=T_5(c)$ a [different eight-column example](EIGHT.md) already gives a loss of two.

## 1. A family of admissible triples

Let $\mathcal F$ be the following family of sets of three positions.

$$
E\in\mathcal F \iff c(E)\ge R\quad\text{and}\quad
T_3(c\text{ outside }E)\ge V .
$$

Every passing first row is supported on at most three positions. Any sets witnessing the two tests must be disjoint, because the sum of both rows on their union cannot exceed its total capacity. For every $E\in\mathcal F$, **each pair** in $E$ has capacity sum strictly below $R$. Otherwise the pair and the disjoint second witness would reach the joint target on five positions. It follows that every feasible row supported on $E$ is positive on all three of its positions. Such rows exist since $c(E)\ge R$, and all pass. In particular any feasible row with two or four positives fails.

Write $t$ for the number of unit capacities. A fixed list can leave all these positions unasked. Their entries are zeros and ones with known sum, so rearranging them does not affect either peak. For a possible exception of depth $d$ put $h=m-d-1$. We only need to check

$$
3\le d\le m-3,\qquad 0\le t<h .
$$

A path in the tree leaves at least $h+1$ positions hidden. A pair of lists of cost at most $d+1$ leaves at least $h$. In either case some hidden position has capacity at least two.

## 2. Two positive answers

Let $I$ be the positions queried so far, $J$ those with a positive first-row answer, and $L$ the unasked positions. An active triple $E$ has $E\cap I=J$. With $J=\{i,j\}$, let

$$
P=\{\ell\in L:\{i,j,\ell\}\in\mathcal F\},\qquad
N=|L|,\quad q=|P|,\quad p=|\{\ell\in P:c_\ell\ge2\}|.
$$

The test with $b$ further queries is

$$
p\le b \quad\text{and}\quad \min(q,N-q)\le b. \tag{1}
$$

**Sufficient for a fixed continuation.** The actual answers determine the remaining mass. If this mass is one, there is just one more positive and the question is membership in $P$. Read the smaller of $P$ and its complement in $L$. If the mass is at least two, read the $p$ nonunit candidates. A passing row must show the entire remaining mass at one of them. Zero remaining mass forces failure.

**Necessary against the chosen sequential replies.** Answer the first positive at $i$ with $c_i$. The second positive at $j$ permits two probes. Their answers are chosen before any third position is specified.

* For the first probe set $x_j=c_j$. If $P$ is nonempty, $w=R-c_i-c_j$ is positive and fits every candidate. When $w=1$, follow zero answers after $j$. If a candidate and a noncandidate both remain hidden, putting the unit at either of them gives opposite decisions. Thus one entire class must be read. For $w\ge2$ a hidden candidate and any other hidden position would let a passing completion give a unit to a zero and produce four positives. This forces all candidates.
* For the second probe set $w'=\max(2,R-c_i-c_j)$ and $x_j=R-c_i-w'$. If a nonunit candidate exists, this answer is positive, fits at $j$ and leaves a mass that fits **every** nonunit candidate. In the only adjusted case $w=1$, the inequality $c_i+c_\ell<R$ gives $c_j\ge c_\ell\ge2$. The same change to four positives now forces all $p$ nonunit candidates to be read.

These probes use the **same** first positive and may use different second positives. The sequential strategy must handle both when relevant. To follow zero answers, take at most $b$ further positions along that path. The all-zero continuation itself need not be feasible. If one of the specified completions still matches the path, feasibility on that completion supplies the depth bound and fixes the decision. This point is formalized in [Branch.probe](formal/SupportProbe.lean).

## 3. Before the second positive

When $|J|\le1$, every active triple can be realized with the first positive filled to capacity, if one has been seen. There are at least two hidden positives in such a realization.

If a hidden zero also exists, these replies do not certify success. A hidden positive of size at least two can donate one unit to the zero, producing four positives. If all hidden positives equal one, merge two at a hidden positive position of capacity at least two. If every hidden positive has capacity one, a hidden nonunit zero exists. Move the two units there, leaving only two positives. These alternatives preserve all queried values. Thus a leaf requires no active triple or every hidden position in every active triple. At least three positions are hidden, so the latter can occur only with three hidden and no positive observed.

For the depth screen try every next position. One choice must pass both the zero and positive branches, with one less query on each. Until the second positive, use full capacity for the first positive. At the second, use (1). A branch with no active triple is harmless and may be padded.

For the two-batch test, try each first set $I$ of size at most $d+1$. For each pattern $J$ of zero or one observed positive, seek a **single** hidden set $H\subseteq L$ of size $h$ such that for every active $E$,

$$
H\subseteq E\quad\text{or}\quad H\cap E=\varnothing . \tag{2}
$$

Ask $L\setminus H$ in the second list. If any compatible row passes with support $E$, the same combined replies force success. In the first case all entries outside $E$ are known zeros. In the second case the entire mass on $E$ is already visible. For two observed positives use (1) with $b=|L|-h$. With three or more, no new queries are necessary. This gives a sufficient test even if some other two-batch plans are missed.

## 4. A finite catalog without capacity bounds

Order the triples by coordinatewise comparison of their increasing position lists. The condition $c(E)\ge R$ is a down-set because moving to earlier positions never decreases the capacity sum. For the second condition, the first three positions outside $E$ are among the first six. The triples on these first six positions whose sums reach $V$ are another down-set.

Enumerate both down-sets independently. Pull the second back along the map sending $E$ to the first three positions outside it. Intersect with the first and remove duplicates and the empty family. This can include pairs of down-sets that no single capacity vector realizes. It covers every nonempty family in Section 1. For $t$ unit columns use the last $t$ positions. There is no pruning by compatibility with ties, numeric margins or unit positions.

| Columns | First down-sets | Second down-sets | Distinct nonempty families |
|---:|---:|---:|---:|
| 6 | 66 | 66 | 1,376 |
| 7 | 352 | 66 | 10,872 |
| 8 | 2,431 | 66 | 89,399 |

For each row below, counts correspond to $t=0,1,\ldots,h-1$ in that order. The same family can occur in more than one row. These are counts passing the necessary screen, without subtracting families admitted at lower depths.

| $m$ | $d$ | $h$ | Families retained at each $t$ | Without a sufficient plan |
|---:|---:|---:|---|---:|
| 6 | 3 | 2 | 85, 85 | 0 |
| 7 | 3 | 3 | 20, 20, 20 | 0 |
| 7 | 4 | 2 | 874, 962 | 0 |
| 8 | 3 | 4 | 20, 20, 20, 20 | 0 |
| 8 | 4 | 3 | 417, 417, 465 | 0 |
| 8 | 5 | 2 | 7,429, 10,091 | 0 |

Both programs found a plan for every retained family. As a control, the actual nine-column family with two units passes the depth-five screen and is left unresolved by the six-query plan test. That failure alone would give no lower bound. The [nine-column lower bound](../triple/nine/NineExact.lean) separately rules out every cheaper plan.

## 5. Formal scope and replay

The [formal model](formal/SupportGame.lean) defines `Screen` and `Plan` using only the triple predicate and the set of nonunit positions. Its `PairPlan` uses lists instead of the counts in (1). One list covers the nonunit candidates. Another leaves only candidates or only noncandidates hidden. Such lists exist exactly under (1). The definition of `UniformOn` is (2). The programs can pad any shorter continuation to the indicated length. Padding preserves these properties.

| Lean file | Checked implication |
|---|---|
| [DisjointSupport](formal/DisjointSupport.lean) | For general ranks, disjointness, the support characterization, smaller subsets and realization of every admissible support. |
| [SupportReplies](formal/SupportReplies.lean) | Uniform full and heavy replies for triples. |
| [SupportLeaves](formal/SupportLeaves.lean) | Splitting, merging, the mixed-leaf contradiction and the sufficient uniformity test. |
| [SupportProbe](formal/SupportProbe.lean), [SupportScreen](formal/SupportScreen.lean) | A correct shallow tree must pass the screen under the nonunit condition. Repeated questions are allowed. |
| [SupportPlan](formal/SupportPlan.lean) | A successful plan test implies a valid strategy in the project's two-batch model. |
| [SupportBound](formal/SupportBound.lean) | Unit positions can be hidden. The theorem `Transfers.DisjointSupport.Problem.of_check` takes the finite implication as an explicit hypothesis. |

Run from the repository root using Python 3.10+ with assertions enabled. The last command requires Lean 4.37.1.

~~~sh
python -B tourism/adaptivity/batches/extensions/check_supports.py
python -B tourism/adaptivity/batches/extensions/replay_supports.py
python -B tools/check.py --track proofs --proofs-only
~~~

[The first program](check_supports.py) grows down-sets through their immediate predecessors, transposes the catalog and evaluates many families in parallel as bits of Python integers. [The second](replay_supports.py) removes upper cones, examines one family at a time, and finds hidden sets by grouping columns with equal incidence across active triples. It compares the complete catalogs and the smallest first-list size accepted by the test for every retained family. These are two implementations within the same project. They share the mathematical reduction. External review remains open.
