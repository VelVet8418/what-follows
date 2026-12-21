# How many questions does a second letter save?

**合成账本 · [Lean 已核验四项最优成本](gates/) · 表数来自有限计算。** 两组各取最旺四列。每列总数依次为 `7 7 6 6 6 3 3 2 2 2`，再添一至三个容量为 1 的列。第一组总数 19，两组达标门槛分别为 19 和 20，均含等号。第二组总数随列数变化。逐问始终要 7 问，一次写好清单始终要 10 问。只收两封信时，末尾每添一列，恰好多花一问。

| Unit columns · 容量为 1 的列 | Feasible · 可行表 | Passing · 达标表 | Sequential $D$ | Two lists $B_2$ | Fixed $F$ |
|---:|---:|---:|---:|---:|---:|
| 1 | 1,152,392 | 29 | 7 | 8 | 10 |
| 2 | 2,158,417 | 30 | 7 | 9 | 10 |
| 3 | 4,011,983 | 31 | 7 | 10 | 10 |

The counts are finite calculations. Below is an AI-assisted written proof for a family containing the [nine-column ledger](../triple/nine/). [GatesExact](gates/GatesExact.lean) proves the four cost formulas for the entire family in Lean 4.37.1. The [proof map](gates/) also gives a comparison that holds the number of columns fixed at thirteen. Independent human review remains open.

## Result and model

Fix integers $r\ge3$, $n=r-1$, $q\ge n$ and $t\ge1$. The capacities $c$ are in decreasing order by block, with arbitrary order within each block. Call the two columns of capacity three the gates.

| Block | Columns | Capacity each |
|---|---:|---:|
| $B$ | $n-1$ | $n+4$ |
| $A$ | $n$ | $n+3$ |
| $G$ | $2$ | $3$ |
| $O$ | $q$ | $2$ |
| $L$ | $t$ | $1$ |

There are $m=2n+1+q+t$ columns. Put $s=n(n+3)$, $R=s+1$ and $V=s+2$. All nonnegative integer first rows $x\le c$ with sum $R$ are feasible. The other row is $c-x$. The largest $r$ entries in each row must sum to at least $R$ and $V$ respectively. The witnessing sets may differ.

One question reveals a whole column. Count all questions, including repeats. Minimize worst-case cost over feasible inputs. We use deterministic sequential trees, two lists with the entire first reply available before choosing the second list, one fixed list, or a prefix of the indicated order. Lists may be empty. Computation on observed replies is free.

**Proposition.** The respective costs satisfy

$$
D=q+n+1,\qquad B_2=D+\min(n,t),\qquad F=P=D+n.
$$

Varying $t$ from 1 through $n$ realizes every loss from 1 through $r-1$ while holding $D$ and $F$ fixed. For every $m\ge4r-3$ take $t=r-1$ and $q=m-3r+2$. This gives a loss of $r-1$ in $m$ columns. The [earlier family](EQUAL_RANKS.md) has a [Lean proof](../triple/lower/FORMAL.md) starting at $4r-2$. A matching general upper bound at ranks above three uses the separate [written argument](../higher/README.md). The least possible dimension is a separate question.

**Holding the number of columns fixed.** For $1\le e\le r-1$ and $m\ge3r-2+e$, choose $t=e$ and $q=m-2r+1-e$. Then $q\ge r-1$. The example needs $m-r+1-e$ sequential queries, $m-r+1$ in two lists and $m-e$ in one fixed list or a prefix. This keeps the two-list cost constant as $e$ varies over its allowed range. The capacities and the second-row total change. See [every_loss](gates/GatesExact.lean).

## 1. Which rows pass?

Let $P_0=B\cup G$, $C=A\cup P_0$ and $T=O\cup L$. For a set $W$ write $c(W)$ and $x(W)$ for sums. We have

$$
c(B)=s-4,\quad c(A)=s,\quad c(C)=2s+2=R+V-1.
$$

The first threshold forces the support $X$ of $x$ into at most $r$ positions. Any second witness $Y$ of size $r$ must have $c(X\cup Y)\ge R+V$. The $2r-1$ largest capacities sum to $c(C)$, so $X$ has exactly $r$ elements and is disjoint from $Y$. Conversely, for a support of size $r$, a disjoint set of $r$ positions of capacity at least $V$ suffices.

At most $n-1$ members of $C$ in $X$ would give capacity at most $c(B)+4=s$. There are two remaining possibilities.

* If $Z=X\cap C$ has size $n$, the largest $r$ capacities outside $X$ are on $C\setminus Z$. The one outside position in $X$ has capacity at most two. Thus $s-1\le c(Z)\le s$. Since $c(Z)=s+|Z\cap B|-n|Z\cap G|$, either $Z=A$ or $Z$ consists of all $B$ and one gate.
* If $X\subseteq C$, the largest disjoint capacity is $c(C)-c(X)+2$, using one member of $O$. Hence $s+1\le c(X)\le s+2$. Now $c(X)=s+n+3+|X\cap B|-n|X\cap G|$. This requires both gates and either $n-2$ or $n-1$ members of $B$.

The full list follows by fitting $s+1$ units on these supports. All unmentioned entries are zero. Each line also satisfies the disjoint-capacity test.

| Type | Assignments in the first row | Count |
|---|---|---:|
| I | Fill $A$. Put one unit at any member of $T$. | $q+t$ |
| II | Fill $A$ except for one unit missing at one member. Fill one member of $O$. | $nq$ |
| III | Fill $B$, one gate and one member of $O$. | $2q$ |
| IV | Fill $P_0$ except for one unit missing at any one member. | $n+1$ |
| V | Fill both gates, all but one member of $B$ and one member of $A$. | $n(n-1)$ |

Thus $(n+3)q+t+n^2+1$ rows pass.

## 2. How to ask

Fix $b\in B$. Ask $b$ first.

* If its value is zero, read $A$. Only I, II and V with $b$ omitted remain possible. At $x(A)=s-1$, read $O$ and test II. At $x(A)=s$ or $n+3$, read the rest of $P_0$. In the first case require zeros there. The unit left over is then somewhere in $T$. In the second case test V with $b$ omitted. Reject every other sum.
* If its value is positive, finish reading $P_0$. At a remaining balance of two read $O$ and test III. At a remaining balance of $n+3$ read $A$ and test V. At zero balance test IV. Reject every other balance.

These tests determine the verdict since every specified pattern accounts for the entire total, apart from the free location in I. Both branches cost at most $q+n+1$ since $q\ge n$. The prefix $C\cup O$ covers all routes, giving $F\le P\le D_0+n$ for $D_0=q+n+1$.

A second plan asks both gates together. If both are zero, ask $B\cup T$. Require zeros on $B$ and either a single unit on $T$ or a single two on $O$ with the rest of $T$ zero. The unobserved $A$ must be full or short by one unit. If only one gate is positive, ask $B\cup O$ and test III. If both are positive, ask $B\cup A$ and test IV or V. This costs at most $D_0+t$. Together the two plans give $B_2\le D_0+\min(n,t)$.

## 3. Sequential and fixed lower bounds

On a passing input, moving one unit from a position of value at least two to a zero produces $r+1$ positive positions and fails. Every capacity is positive. A correct decision cannot leave both endpoints hidden.

For the sequential lower bound use III. Fill $B$ and keep all entries of $A\cup L$ zero. Reserve the positive gate and the positive member of $O$ independently for the last distinct position queried in each block. Repeats get the same answer. Every partial transcript extends to such a row. A cost below $D_0$ leaves at least $n+1+t>r$ positions hidden, hence a hidden zero. Until all of $B$, both gates and all of $O$ have been queried, there is a passing completion with a hidden positive of value at least two. This forces $D\ge D_0$.

For a fixed list, any two distinct columns with at least one outside $L$ can be the endpoints of the move above. The supports of II–V separate every such pair, and all their positive entries are at least two. To check within a block, vary the omitted $B$ or the selected $A$ in V, or vary the gate or the member of $O$ in III. Between blocks, II separates $A$ from $B$ and $G$, III separates $A$ from $O$, IV separates $O$ from $B$ and $G$, and III can exclude either gate while including $B$. Every column outside $L$ occurs in at least one such support. Any omitted set of size $t+1$ contains one of these pairs. This gives $F\ge m-t=D_0+n$.

## 4. Why the first letter cannot do better

Let $e=\min(n,t)$. Suppose a two-list strategy costs at most $q+n+e$. Its first list has set $I$. Fix one feasible first reply and let $Q$ be the union of both lists on that reply. All rows agreeing on $I$ receive the same second list. At least $m-(q+n+e)=n+1+t-e\ge r$ positions remain hidden.

**Forcing rule.** If a passing row has a hidden entry of value at least two, every hidden entry must be positive by the unit move. In that case the hidden set equals its support because the support has size $r$. This exceptional case matters when exactly $r$ positions are hidden.

We use two ways to exclude the exception. A positive first reply already puts a member of the support in $Q$. Alternatively, suppose another passing row with the very same first reply has a different support and a value at least two somewhere on the first support. If the first support were entirely hidden, the second row would have that hidden large value and a hidden zero, which is impossible. In either situation the entries of value at least two in the first row are forced into $Q$.

### A. All of $A$ or all of $T$ is in $I$

Force $P_0\cup O$ as follows. Use III with all $B$ full.

* If all $O$ have been asked, put the two at a fixed member of $O$. Use either gate when both are hidden, use the hidden gate when just one is hidden, and fix either gate otherwise. The observed two and the possible positive positions force all of $P_0$.
* Otherwise let the two vary over $O\setminus I$. If neither gate is queried, vary the gate as well. Each support has a different partner sharing the positive block $B$. If both gates are queried, fix one as positive. These choices force $P_0\cup O$.
* If some $O$ remains unqueried and exactly one gate was asked, fill the observed gate in III and again vary the two over $O\setminus I$. Add one row of IV whose missing unit is on the hidden gate. Its first reply is identical. The observed three now forces all required positions across these rows.

This costs at least $|A|+|P_0|+q=q+2n+1$ when $A\subseteq I$, and at least $|T|+|P_0|=q+t+n+1$ when $T\subseteq I$. Both exceed budget.

### B. Both $A$ and $T$ have unasked members and $I$ misses $P_0$ entirely

Reply zero everywhere. Use one IV, and a V for each unasked member of $A$, with one fixed omission in $B$. For each unasked member of $O$ include a III with a fixed gate. The IV and V supports overlap on both gates, and every III shares a gate with IV. All positive entries are at least two. Together they force $C\cup O$, exceeding budget.

### C. A member of $P_0$ was asked, no member of $A$ was asked, and only one member of $T$ is unasked

Use V with a fixed omission in $B$ and vary the chosen position in $A$. There are at least two such positions. The supports intersect on both gates, so $A\cup G$ is forced. Including $|T|-1$ earlier questions gives at least $n+2+q+t-1=q+n+t+1$.

### D. All remaining first sets

There is a question in $P_0$, an unasked member of $A$ and an unasked member of $T$. Fill the asked members of $A$ and answer zero elsewhere. For each unasked member of $L$ use I with the unit there. For each unasked member of $O$ use II with the two there and the deficit at a fixed unasked member of $A$. Either a member of $A$ was asked, giving a positive reply, or at least two members of $T$ are available, giving distinct supports that share large entries in $A$. Thus $A\cup O$ is forced.

At most $e$ questions remain outside $A\cup O$, including one already spent in $P_0$. Since $t\ge e$, some member of $L$ stays hidden. Put the extra unit there in I. Moving this unit to any hidden member of $P_0$ would leave the full $A$ and one more positive in $C$. This appears in none of I–V and fails. Every member of $P_0$ is therefore required, again exceeding budget.

This proves the claimed costs. In each case the first reply was fixed before the second list. The final indistinguishable pair may depend on that second list. Repeated questions can only reduce the number of distinct positions observed.

## 5. Reproduce the checks

Run from the repository root with Python 3.10+ and assertions enabled.

```sh
python -B tourism/adaptivity/batches/gap/check_two_gates.py
python -B tourism/adaptivity/batches/gap/count_transcripts.py
```

* [Transfers](check_two_gates.py) checks 17 synthetic cases at ranks 3–7. It enumerates candidate supports via the disjoint-witness inequality, verifies the five patterns and tests every incident move by direct peak sums. Testing every changing move suffices for the proposed plans. Rows with the same observed answers are connected by unit moves among unasked positions. The path is constant along that connection, so a change in the verdict would include a tested edge. For each first set up to permutations within capacity classes, the script checks the prescribed reply. A bound on nonneighbors rules out every follow-up within the smaller budget.
* [Reply counts](count_transcripts.py) imports no project modules. It visits rows with at most $r$ positive positions and tests the second peak directly. For a fixed set of questions the number of completions of a reply with residual total $b$ equals the coefficient of $z^b$ in the product of $1+z+\cdots+z^{c_i}$ over the unasked positions. Comparing it with the passing count detects ambiguous replies. Minimax over these partitions recovers all four costs on 14 cases at ranks 3–5. Permuting equally capacitated hidden columns preserves all replies so far. For $r=5,q=t=4$, the calculation counts 2,469,130,258 feasible rows and 49 passing rows. It does not materialize every feasible row.

两套算法都在项目内部完成。一般构造给出 $D=q+r$，$B_2=D+\min(r-1,t)$，$F=P=D+r-1$。取 $t=r-1$ 时，从 $4r-3$ 列起每个规模都能构造出两批多花 $r-1$ 问的合成例子。这组例子的四项最优成本已有 [Lean 证明](gates/GatesExact.lean)。在秩大于三时，对所有账本都成立的相应上界仍依赖一般长前缀的纸面论证。欢迎在[原讨论](https://github.com/VelVet8418/what-follows/discussions/7)核对第 4 节，尤其是刚好剩下 $r$ 列没有询问的情况。
