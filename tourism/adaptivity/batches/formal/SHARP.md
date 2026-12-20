# The sharp loss for two batches

[BatchSharp.lean](BatchSharp.lean) proves the optimal uniform bound separately at each number of columns. The result uses the two-row model and two peak entries in each row.

| Number of columns | Maximum extra cost of using two batches |
|---|---|
| $3\le m\le4$ | $0$ |
| $m\ge5$ | $1$ |

The full theorem `Transfers.best_two_batch_constant m n` states that the universal bound $B_2-D\le n$ holds precisely when $m\le4$ or $1\le n$, for natural $n$, positive capacities and $0<R<\sum_i c_i$. The stronger small-dimension theorem `Transfers.two_batches_small` applies to every Boolean decision on the fixed-total domain, including zero capacities.

## Concrete family

For $q\ge1$, take the columns $A,B,C$, a set $G$ of $q$ candidates, and a final column $E$. Their capacities are $4,3,3$, then $q$ copies of $2$, then $1$. Take $R=5$ and strict caps $u=4$, $v=5$. The family has $m=q+4$ columns and total capacity $11+2q$.

The theorem `Transfers.sharp_two_batches q one` uses the explicit [capacity function](BatchSharpData.lean) and proves

$$
C_{\max}=2,\qquad D=q+2,\qquad B_2=F=P=q+3.
$$

The prefix minimum $P$ holds for every permutation, even one that ignores the capacities. A first batch of $q$ queries and two subsequent singleton batches attain $D$. At $q=1$ this gives the [five-column instance](../../five.json) with $D=3$ and $B_2=F=4$.

## Passing allocations and the three-batch strategy

[BatchSharpClassify.lean](BatchSharpClassify.lean) shows that exactly the following conditions can give a positive decision.

* $x_B+x_C=5$.
* One of $A,B,C$ carries three and one candidate carries two.
* $A$ carries four and both $B,C$ are empty.

The first row must concentrate all five units in two places. If those places are $A,B$ or $A,C$, the complementary row cannot attain the required six units in a pair.

Choose any candidate $J$. Ask $B$ and $G\setminus\{J\}$ in the first batch. [BatchSharpTests.lean](BatchSharpTests.lean) and [BatchSharpPlan.lean](BatchSharpPlan.lean) use the following continuations.

| Replies | Next query | Last query |
|---|---|---|
| $B\ne0$ | $C$ | $J$ |
| $B=0$, then $A=3$ | $A$ | $J$ |
| $B=0$, then $A=4$ | $A$ | $C$ |
| $B=0$, then $A\notin\{3,4\}$, all queried candidates zero | $A$ | $E$ |
| $B=0$, then $A\notin\{3,4\}$, some queried candidate positive | $A$ | $C$ |

Each list covers the worst case. An implementation can terminate earlier whenever the answer is forced. [`TwoFinalQuestions.adaptive`](BatchSharpTree.lean) compiles this form of plan into an unrestricted decision tree.

## Lower bound for two batches

Fix the first list. The proof finds a **single common vector of first replies** such that each pair of unasked columns supports a decision change. The completions may depend on that pair. [BatchSharpLower.lean](BatchSharpLower.lean) proves that the second batch must then leave at most one column unasked. It covers lists with repeated questions.

[BatchSharpMoves.lean](BatchSharpMoves.lean) and [BatchSharpHard.lean](BatchSharpHard.lean) group the cases by the visible columns. Write “high” for $A,B,C$. Give zero everywhere in the first list except for an indicated value.

1. If every candidate is visible, put two on one candidate. Any hidden pair contains a high column. Put three on that high column.
2. If some candidate and two high columns are hidden, use zero replies. When the pair contains a candidate, complete it with a hidden high column outside the pair. Otherwise a high member of the pair can be completed using a hidden candidate.
3. If some candidate and both $A,E$ are hidden, zero replies also work. A pair consisting of $A$ and a candidate uses four at $A$ and one at $E$. For a pair containing a candidate but omitting $A$, use three at $A$ and two on that candidate. A pair without candidates uses a high member and a hidden candidate.
4. In the remaining cases at least one of $B,C$ is visible, and at least one of $A,E$ is visible. Put three on a visible member of $B,C$. Every hidden pair has either a candidate or the other member of $B,C$, which can take the remaining two.

In each case the passing completion has a positive entry of at least two in the prescribed pair and zero at the other member. Moving a unit within the pair creates three positive entries, forcing a negative decision. This gives $B_2=F=m-1$. The [one-question theorem](BatchBound.lean) now yields $D\ge m-2$, matching the three-batch strategy.

[BatchSharpCert.lean](BatchSharpCert.lean) proves the certificate bound. Any two observed positive entries suffice. If their sum is five, all other entries are determined. If their sum is smaller, every completion has a third occupied column. At the passing allocation supported on $B,C$, one query always leaves a positive position and an empty position hidden, so a single query does not certify the decision.

## Checking

[MODULES_SHARP.txt](MODULES_SHARP.txt) appends ten modules to [MODULES.txt](MODULES.txt). The [main build instructions](FORMAL.md) apply unchanged. The final theorems have only the standard Lean axiom dependencies `propext`, `Classical.choice` and `Quot.sound`.
