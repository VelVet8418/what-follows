# 留出第三个位置 · When a fixed list loses at most one question

第一组要靠最旺三列凑齐全年总数 $R$，其中 $R\ge6$。将正整数容量从大到小排好，记 $w=\max(2,R-c_1-c_2)$。若排除最大两列以后，剩下最大的 $k$ 列合计仍有至少 $V+w$，那么提前写好一份名单，最坏也只比逐次问多花一问。这里 $V$ 是第二组最旺 $k$ 列要达到的门槛，含等号。列数、容量和第二组峰长没有固定上限。

为什么要留出 $w$？把第一组的数放在两大列和另一列上。就算第三列拿走了 $w$，第二组仍有足够容量。第三列可以放在许多不同位置，逐问策略也必须花问题找它。

在[八列合成账本](EIGHT.md)里，$w=2$，去掉 9 和 7 后，下一组三列合计只有 $7+6+3=16$，小于 $19+2$。所以这条一问界没有排除八列例子。

## Statement

Take the [full-column model](../../README.md) with positive integer capacities, nonnegative integer rows $x+y=c$, and $\sum x=R\ge6$. Both tests must hold,

$$
T_3(x)\ge R,\qquad T_k(y)\ge V .
$$

Here $T_j$ sums the largest $j$ entries and $V$ is an integer. Choose two distinct positions $i,j$ of largest capacity, with arbitrary tie breaking. Let $w=\max(2,R-c_i-c_j)$. If some set $W$ of $k$ positions outside this pair satisfies

$$
\sum_{\ell\in W} c_\ell \ge V+w ,
$$

then $D\le B_2\le F\le D+1$. The optimal costs are deterministic and worst-case, with one unit per reading. The [formal statement](formal/ThirdBound.lean) uses a list of distinct positions for $W$ and the strict cap $v=V-1$. Its proof supplies a fixed list of length at most $d+1$ for **any** correct tree of depth at most $d$. The order of the input columns is irrelevant.

## The fixed list

Set $E=\{p\notin\{i,j\}:c_p\ge w\}$. Read $i,j$ and all of $E$.

* For $w=2$, all omitted capacities are one. The answers determine the number of omitted ones in the first row. Their arrangement changes neither peak.
* For $w>2$, a passing row has at most three positive entries. If an omitted position were positive, the sum of its capacity and the two largest would be below $R$. Thus all omitted first-row values must be zero on any passing completion. This is possible only if the answers sum to $R$, in which case the full row is known.

[ThirdTargets](formal/ThirdTargets.lean) proves sufficiency without a condition on $V$.

## Why a tree must pay for almost the whole list

If $d\le1$, the tree itself is a fixed list. If $d\ge m-2$, read any $m-1$ positions. Otherwise $2\le d\le m-3$, and $|E|\le1$ is immediate. Suppose $|E|\ge2$.

Choose $a,b\ge2$ with $a+b=R-w$, $a\le c_i$, $b\le c_j$. This is possible because both leaders have capacity at least $w\ge2$, and $4\le R-w\le c_i+c_j$. For every $p\in E$ put $a,b,w$ at $i,j,p$ respectively, zero elsewhere. Each placement passes. The first row has only three positives, and the second row loses at most $w$ from the capacity on $W$.

Follow the tree, giving the prescribed answers on the leaders and zeros elsewhere until a first visit would leave just one candidate in $E$ unvisited. On that visit put $w$ at the position being read and follow the resulting feasible row. This rule reserves a choice of two candidates up to that visit.

* If the tree stops earlier, two untouched candidates remain. Put $w$ at one and move a unit to the other. Both answers to the tree are identical, but the move raises the number of positive entries to four.
* Otherwise the position carrying $w$ is read. At least three positions remain unread, so one of them has value zero. Either unread leader could give this zero a unit, again causing failure without changing a reply. Hence both leaders have been read, along with at least $|E|-1$ candidates.

Thus $d\ge2+|E|-1$ on some path. The fixed list has length $2+|E|$. [ThirdReserve](formal/ThirdReserve.lean) proves the choice of path even for early stopping and repeated visits. [ThirdLower](formal/ThirdLower.lean) supplies the unit transfer and the count. The conclusions are `Transfers.ThirdPosition.fixed` and `Transfers.ThirdPosition.gap`.

## Scope and replay

For example, take the synthetic vector $(8,7,6,5,4,3,1,1)$, $R=13$, $k=3$ and $V=13$. The three capacities after the leaders sum to 15, exactly $V+w$. The first six columns suffice. The argument proves that a fixed list loses at most one question against the optimal tree. It does not assert that this particular list is shortest.

From the repository root use `python -B tools/check.py --track proofs --proofs-only --lean lean` with Lean 4.37.1. This result is independent of the [strict joint-threshold calculation](SUPPORTS.md). It does not require a finite grid or a disjointness assumption.
