# Two batches for rank-three peaks in Lean 4.37.1

For two rows of complementary nonnegative integer counts with positive column capacities, write $D$ for the minimum worst-case depth of a deterministic query tree and $B_2$ for the corresponding two-batch cost. Each row has a threshold on its three largest entries. [TriBound.lean](TriBound.lean) proves

$$
D\le B_2\le D+2.
$$

A query discloses both entries of one column. The first list is fixed. A function of its replies selects the entire second list. Lists may be empty and repeated entries still cost one query each. [TwoBatch.lean](../formal/TwoBatch.lean) defines the model.

## Statements

All public names below are in `Transfers`. In [Top.lean](../../general/Top.lean), `voteN c 3 3 u v` uses strict integer caps. Set $u=U-1$ and $v=V-1$ for the weak thresholds $U,V$. Positivity of the column capacities suffices for the upper bound. The Lean statements allow arbitrary row totals and integer caps.

| Theorem | Conclusion |
|---|---|
| `three_peak_from_adaptive` | A tree of depth at most $d$ implies a two-batch strategy costing at most $d+2$. |
| `three_peak_two_batch_gap` | Given both optima, $D\le B_2\le D+2$. |
| `three_peak_two_batch_optima` | All three optima exist, with $D\le B_2\le F$, $B_2\le D+2$ and $F\le D+3$ for the fixed-list optimum $F$. |
| `three_peak_boundary` | In any nonincreasing capacity order, if the shortest sufficient prefix length $P$ satisfies $P\ge6$ and $d+3\le P$, then $P=d+3$, $D=d$ and the stated order admits a `ThreePeakBoundaryPlan`. |

The last theorem takes any upper bound $d$ on adaptive cost. Write the order as $E,p,L$, with $|E|=d+2$. [TriPrefix.lean](TriPrefix.lean) gives a column $b$ among the first five. [TriPlan.lean](TriPlan.lean) proves `ThreePeakBoundaryPlan.strategy`. The first batch asks the $d+1$ columns of $E$ other than $b$. On each answer list the second batch is either $[b]$ or $[p]$. The function `ThreePeakBoundaryPlan.next` chooses $[b]$ if it suffices on that answer class and $[p]$ otherwise. Its correctness holds for the entire class, even when the class is empty.

For $d\le2$ the whole tree fits into two batches. In larger depth, use the first $d+2$ columns when they suffice. Otherwise the general [prefix theorem](../../general/RankBound.lean) makes the next column sufficient. This yields exactly the boundary configuration. Ties in the given capacity order are unrestricted.

## Proof map

The upper bound formalizes the mathematical argument in Sections 1–6 of *Two batches for two peaks of rank three*. The correspondence below uses the namespace `Transfers.Triple`.

| Section | Lean results |
|---|---|
| 1 | [TriJump.lean](TriJump.lean) normalizes a changing transfer, retaining a second-row witness at the original failure. [TriBuild.lean](TriBuild.lean) proves the exact feasibility test `normal_iff`. |
| 2 | [TriKeyBound.lean](TriKeyBound.lean) proves $K\le t$. [TriUnique.lean](TriUnique.lean) proves uniqueness with the large companions fixed and the boundary capacity gap. |
| 3 | [TriDelta.lean](TriDelta.lean) proves $J\le K$ using the reply schedule in [TriDeltaTrace.lean](TriDeltaTrace.lean) and a transfer that preserves all prior replies. |
| 4 | [TriTail.lean](TriTail.lean) bounds each tail capacity. [TriTop.lean](TriTop.lean) places every normal triple in the first five. [TriSync.lean](TriSync.lean) aligns two hypothetical companion allocations. [TriCommon.lean](TriCommon.lean) proves they have the same witness triple and discharges every field of `Laws`. |
| 5 | [TriOrigin.lean](TriOrigin.lean) returns to the original companion positions and minimum. [TriOriginExclude.lean](TriOriginExclude.lean) excludes witnesses meeting the fixed companions. [TriOriginException.lean](TriOriginException.lean) proves the exceptional parameter restriction. |
| 6 | [TriDecide.lean](TriDecide.lean) proves sufficiency of asking the boundary column on a branch with a changing transfer. [TriChoiceColumn.lean](TriChoiceColumn.lean) intersects two triples in five columns. [TriChoice.lean](TriChoice.lean) combines the two row namings and covers every branch. |

A normal configuration has two companions $A$ and a disjoint triple $W$ in $E$. At success the recipient has value $t+1$, the companions have values at least $t$ and all remaining entries are at most $t$. The symbols $J,K$ denote $R-U,c(W)-V$ in this orientation. [TriFacts.lean](TriFacts.lean) proves the exact equalities justifying their natural-number representations. For $g=d-3$ and $H=\sum_{i\in L}\min(c_i,t)$, `reserve` is $\max(0,J+1-gt-H)$.

### Two variations in the reply proofs

* When $P=6$, [TriDuel.lean](TriDuel.lean) treats a competing triple inside $E$ and a substitution by $p$ together. Put the reserve on the first queried column of the common pair, then give zero on the other. Reserve a separate zero for the first queried position in the two alternatives. Through three questions, a hidden donor above $t$ and a hidden receiver below $t$ remain. This also covers the case where the reserve equals $t$.
* For two hypothetical triples, [TriSwitch.lean](TriSwitch.lean) preserves both plans until the first query in the symmetric difference of the companion pairs. Choose the pair omitting that query. In the ordinary columns together with $p$, give zeros until the last position receives $t+1$. If it has been seen, identifying the selected companions would require at least three further queries outside this block. A hidden zero remains in the witness or, if the witness has been fully observed, among a fixed tail column and the other block positions. [TriSwitchRun.lean](TriSwitchRun.lean) uses these positions to produce opposite feasible completions.

[TriGame.lean](TriGame.lean) and [TriTrace.lean](TriTrace.lean) record observed positions and preserve every earlier reply when a hidden completion changes. [TriCharge.lean](TriCharge.lean) also allows a choice between two endpoints after observing questions in another block. The tree argument handles repeated queries explicitly.

## Rechecking and scope

[MODULES.txt](MODULES.txt) lists the 130 transitive source modules in dependency order relative to the `adaptivity` directory. The first 51 are existing modules and the remaining 79 are in this directory. Put an empty output directory on `LEAN_PATH`. For each listed file, run Lean 4.37.1 with `-j1 -t0 -DwarningAsError=true` and `-o` followed by the output directory and the module's base name with extension `.olean`. Only Lean's bundled libraries and these project sources are required.

The public `#print axioms` reports use only `propext`, `Classical.choice` and `Quot.sound`. The proof gives query bounds and a mathematical specification of the follow-up function. The polynomial running-time claim in Section 7 lies outside this formalization. The companion development in `lower/` concerns the matching lower bound. The upper bound and its module list require no files from that subdirectory.
