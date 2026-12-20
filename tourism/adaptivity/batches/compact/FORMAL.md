# Full fixed-list saving from $h+k+1$ columns in Lean 4.37.1

For any ranks $h,k\ge 2$ and any $m\ge h+k+1$, [`compact_matching`](CompactMatch.lean) gives one instance with positive column and row totals satisfying

$$
C_{\max}=D=B_2=\min(h,k),\qquad F=P=h+k.
$$

Here $C_{\max}$ is the maximum over feasible rows of the minimum certificate length, $D$ is the minimum worst-case depth of a deterministic decision tree, and $B_2$ is the analogous two-batch cost. The fixed-list optimum $F$ equals the shortest sufficient prefix length $P$ in every nonincreasing capacity order. Ties are unrestricted.

## Parameters

Let $a=\min(h,k)$ and $p=\max(h,k)$. Choose any integer $M\ge 4$. Put $H=M+p-1$ and $N=2H-1$. In [CompactLayout.lean](CompactLayout.lean), `Compact.columns m a p M` consists of the following blocks in order.

| Block | Number | Capacities |
|---|---:|---|
| $A$ | $a-1$ | Each $N$ |
| $W$ | $p$ | $H,H-1,\ldots,M$ |
| $B$ | 1 | 2 |
| $L$ | $m-a-p$ | Each 1 |

Give the row of rank $a$ total $R=(a-1)N+1$. Its top $a$ entries must sum to at least $R$. The complementary row's top $p$ must sum to at least $c(W)-1$, with $c(W)$ denoting the capacity sum on $W$. The strict caps in [`voteN`](../../general/Top.lean) are therefore $R-1$ and $c(W)-2$. Exchange rows, totals and caps when $h>k$.

## Public theorems

All names are in `Transfers`.

| File | Theorem and role |
|---|---|
| [CompactClassify.lean](CompactClassify.lean) | `Compact.Family.classify` gives the exact test on every feasible row. `Compact.Family.two_batch` chooses at most one column after $A$. |
| [CompactLower.lean](CompactLower.lean) | `Compact.active_edge` constructs a changing unit transfer between any two distinct columns when the first lies outside $L$. Exchanging the endpoints covers the other orientation. `Compact.cert_lower` gives a passing row requiring $a$ disclosures. |
| [CompactCosts.lean](CompactCosts.lean) | `certificates_of_adaptive` turns any decision tree into certificates by following each input path. Within `Compact.Family`, the theorems `certificate_max`, `adaptive`, `two_batch_minimum`, `fixed` and `prefix_minimum` prove the five costs directly. |
| [CompactMatch.lean](CompactMatch.lean) | `Compact.ordered_measures` uses explicit parameters for $h\le k$. `reverse_prefix_minimum` transports a fixed prefix order under row exchange. `compact_matching` handles either rank order. |
| [CompactSharp.lean](CompactSharp.lean) | `compact_rank_constant` combines this lower example with [`rank_gap`](../../general/RankBound.lean). A uniform upper bound $n$ on $F-D$ holds exactly when $n\ge\max(h,k)$ in the stated dimensions. |

## Decision after the first batch

With $A$ disclosed let $T=R-x(A)$. Feasibility gives $T=1+\sum_{i\in A}(N-x_i)$. The decision is positive exactly in one of these cases.

* $T=1$.
* $T=2$ and $x_B=2$.
* A column $w\in W$ has $c_w=x_w=T$, and a member $i\in A$ has $N-x_i=T-1$.

By [CompactFirst.lean](CompactFirst.lean), the first test passes exactly when one column carries all residual mass. [CompactCompare.lean](CompactCompare.lean) and [CompactSecond.lean](CompactSecond.lean) bound alternative witnesses for the second row. When a middle column carries all $T\ge 2$ remaining units, a successful second-row witness requires a single deficit of size $T-1$. The middle capacities are distinct, so the first answers determine the only extra column that can matter.

For $m=5$, $h=k=2$ and $M=4$, `compact_five` gives capacities $(9,5,4,2,1)$, row totals $10,11$, strict caps $(9,7)$ and costs $(C_{\max},D,B_2,F,P)=(2,2,2,4,4)$. In `compact_five_decision` the indices start at zero. Ask column 0. Accept a reply of 9 immediately. For replies 8, 5 and 6, check that column 3, 1 or 2 respectively is full. Reject every other reply.

## Rechecking

[MODULES.txt](MODULES.txt) gives 60 sources in dependency order, relative to the `adaptivity` directory. It includes 43 modules of the general proof, five modules of the two-batch proof and the twelve modules here. Put an empty output directory on `LEAN_PATH`. Compile each source with Lean 4.37.1 using `-j1 -t0 -DwarningAsError=true` and `-o` followed by the output directory plus its base name with extension `.olean`. Only Lean's bundled libraries are needed.

The public `#print axioms` reports contain at most `propext`, `Classical.choice` and `Quot.sound`. The five cost proofs are independent of the uniform saving bound. The forward implication of `compact_rank_constant` uses this family, and the converse invokes `rank_gap`.
