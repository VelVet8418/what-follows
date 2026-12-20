# Short prefixes in Lean 4.37.1

The [short-prefix proof](../SHORT_PREFIX.md) studies deterministic queries on two rows of nonnegative integers with known column totals. Write $D$ for the minimum worst-case depth of a decision tree, $F$ for the shortest sufficient fixed list, and $P$ for the shortest sufficient prefix of a given nonincreasing capacity order. Put $r=\max(h,k)$.

## Checked statements

[HigherShort.lean](HigherShort.lean) proves both statements below in the namespace `Transfers`.

| Theorem | Hypothesis on the prefix | Conclusion |
|---|---|---|
| `short_full_prefix_fixed` | $P=D+r<h+k$ | $F=D$ |
| `short_prefix_gap` | $P<h+k$ | $F\le D+r-1$ |

Both statements take the three minima as hypotheses. [RankBound.lean](../../../general/RankBound.lean) proves their simultaneous existence in `rank_optima`. Each capacity must be positive, both ranks must be at least two, and the order must list every column once. Ties may be resolved arbitrarily. The statements accept any natural row total and any integer caps. [Top.lean](../../../general/Top.lean) defines `voteN c h k u v` using strict inequalities. For the inclusive thresholds $U,V$ of the paper, take $u=U-1$ and $v=V-1$.

Since a fixed list can be the first batch with an empty follow-up, the second result gives the desired two-batch upper bound throughout $P<h+k$. See `two_batch_of_sufficient` and `two_batch_between` in [TwoBatch.lean](../../formal/TwoBatch.lean).

## Proof guide

The internal results below are in `Transfers.Higher`, except where indicated. Finite sets of positions are represented by lists without repetitions.

1. [HigherShort.lean](HigherShort.lean) treats depth at most one directly. Otherwise `short_missing` obtains a changing transfer from the insufficient prefix of length $D+r-1$. The argument uses `Dimension.Budget`, `Dimension.simultaneous_budget` and `Dimension.corner_facts` from the [dimension proof](../../dimension/formal/FORMAL.md). These reductions do not require $m\le h+k$ or $F=D+r$. They allow the failing row to be named first.
2. [HigherExchange.lean](HigherExchange.lean) moves companion entries to fill the gaps between the two witnesses. [HigherShortRows.lean](HigherShortRows.lean) and [HigherShortPlay.lean](HigherShortPlay.lean) construct replies forcing all $D$ positions of a list $O$.
3. [HigherLast.lean](HigherLast.lean) proves `forced_last` for any decision function. At the last question, a fixed final reply determines the decision on all compatible completions. [HigherFiber.lean](HigherFiber.lean) uses a unit transfer to obtain two consecutive final replies with opposite decisions.
4. [HigherFill.lean](HigherFill.lean), [HigherCapacity.lean](HigherCapacity.lean) and [HigherWitness.lean](HigherWitness.lean) vary how the remaining mass is allocated. In [HigherRigidity.lean](HigherRigidity.lean), `Fiber.critical` yields $h=D+1\le k$, $U=R$, $V=c(Y)-1$, and unit capacities outside $O\cup Y$.
5. [HigherDuel.lean](HigherDuel.lean) and [HigherPacking.lean](HigherPacking.lean) compare two sets differing in one position. The first query distinguishing the sets selects the set omitting that query. For the capacity comparison it suffices to treat one exchange at a time. [HigherPair.lean](HigherPair.lean) and [HigherSeparated.lean](HigherSeparated.lean) prove that every capacity in $Y$ exceeds every capacity in $O$ by at least two.
6. [HigherSaturated.lean](HigherSaturated.lean) proves the second test is equivalent to $x(Y)\le1$. In [HigherShortFixed.lean](HigherShortFixed.lean), `Critical.erase_bound` gives $c(O\setminus\{a\})+3\le R$ for every $a\in O$. Then `Critical.decision` identifies the full decision with $R\le x(O)+1$ and `Critical.sufficient` proves that asking $O$ suffices.

The Lean conclusions concern the optimum costs and the internal lists just described. Identifying those lists explicitly with consecutive positions of the given order, the numerical converse in Section 5, and the [long-prefix argument](../LONG_PREFIX.md) remain outside these two formal statements.

## Rechecking

[MODULES.txt](MODULES.txt) lists 104 source files in dependency order relative to the `adaptivity` directory. Sixteen files are in this directory. Use the matching [dimension sources](../../dimension/formal/), which expose the reductions above. Put an initially empty output directory on `LEAN_PATH` and invoke Lean 4.37.1 once per line. Only Lean's bundled libraries and the listed sources are needed.

```text
lean -j1 -t0 -DwarningAsError=true -R <source-directory> -o <output-directory>/<stem>.olean <source-file>
```

The `#print axioms` reports for both public results list only `propext`, `Classical.choice` and `Quot.sound`.
