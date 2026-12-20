# Two batches in Lean 4.37.1

The main result compares two batches of exact column queries with a deterministic decision tree. For each positive column-capacity vector, each natural first-row total and any integer caps, the optimal costs satisfy

$$
D \le B_2 \le D+1,\qquad D\le B_2\le F\le D+2.
$$

Both rows use the sum of their two largest entries. The statement includes infeasible inputs and dimensions below three, where the definitions still make sense. An optional separate result gives all the query costs on the matching family for two arbitrary peak lengths.

## Public results

All names in the first column belong to the namespace `Transfers`.

| Theorem | Meaning |
|---|---|
| [`two_batch_iff`](TwoBatch.lean) | One second list for each attainable first transcript is equivalent to a single function from answer lists to query lists. |
| [`adaptive_of_two_batch`](TwoBatch.lean) | A decision tree can implement any two-batch strategy at the same cost. |
| [`depth_two`](TwoBatch.lean) | A tree with depth bound at most two can be implemented in two batches at that bound. |
| [`two_batch_boundary`](BatchBound.lean) | In any nonincreasing capacity order with shortest sufficient prefix length $P\ge5$ and depth bound $d\le P-2$, one has $d=D=P-2$ and a plan with two choices of omitted column. |
| [`two_batch_from_adaptive`](BatchBound.lean) | Every depth bound $d$ implies a two-batch bound $d+1$. |
| [`two_batch_gap`](BatchBound.lean) | $D\le B_2\le D+1$ for given minima. |
| [`two_batch_optima`](BatchBound.lean) | The three costs $D,B_2,F$ are attained simultaneously and satisfy the displayed bounds. |
| [`matching_two_batches`](BatchFamily.lean) | For $h,k\ge2$ and $q\ge p=\max(h,k)$, one instance has $C_{\max}=\min(h,k)$, $D=B_2=q+1$ and $F=P=q+p+1$ in every nonincreasing order. |

## Definitions and quantifiers

* [`Transfers.lean`](../../Transfers.lean) uses `Row m = Fin m → Nat`. The predicate `Feasible c R x` requires every entry to be at most the corresponding public capacity and the row sum to equal $R$.
* [`Peaks.lean`](../../Peaks.lean) defines the complementary row by coordinatewise subtraction. The decision `vote c u v x` requires a pair of distinct positions with sum strictly greater than $u$ in the first row and a possibly different such pair with sum strictly greater than $v$ in the second. The manuscript's weak thresholds are $U=u+1$ and $V=v+1$.
* [`Adaptive.lean`](../../Adaptive.lean) defines a tree with an outgoing branch for each natural reply. Depth is measured only on feasible inputs.
* [`TwoBatch.lean`](TwoBatch.lean) defines `TwoBatchAtMost c R f d` by a fixed list `q` and a function `second : List Nat → List (Fin m)`. On a feasible input $x$, the second list is `second (q.map x)`. Its length plus the first length is at most $d$. The condition `SecondSufficient` quantifies over **every pair** of feasible rows with that first transcript. Agreement on the second list must force agreement of decisions. Either list may be empty. Repeated indices cost one question each.
* [`BatchChoice.lean`](BatchChoice.lean) defines `BatchChoice`. After asking $E$ except for $b$, either $b$ or the boundary column $p$ determines the outcome on that branch. [`BoundaryPlan`](BatchPrefix.lean) supplies two distinct choices of $b$ from the same prefix. The choice of the second query need only be justified on attainable transcripts.

## Correspondence with the [mathematical proof](../BATCH_PROOF.md)

The Lean variables use $d=P-2$, a list $E$ of length $d+1$, a single index $p$ at position $P$, and a nonempty tail $L$. In the normalized orientation $A\ge t\ge1$ and $A+t=u$. The two columns of the second-row witness are $b,h$. The functions $J,K$ take natural parts of signed differences. The equalities `Normal.j_eq` and `Normal.k_eq` prove the differences are nonnegative whenever they are used as masses.

| Step | Main files and conclusions |
|---|---|
| Initial data | [BatchBase](BatchBase.lean), [BatchFrame](BatchFrame.lean) and [BatchFacts](BatchFacts.lean) define ordered cuts, row exchange, unit transfers and the sums on disjoint blocks. |
| Sections 1–2 | [BJump](BJump.lean) proves `normalize` and `normalize_overlap`. The auxiliary [list rule](BJumpList.lean) gives both endpoint rows before the witness for the second row is used. [BatchBuild](BatchBuild.lean) proves both directions of the numerical feasibility criterion and realizes prescribed splits on the pair. |
| Section 3 | [BKeyBound](BKeyBound.lean) gives $K\le t$. [BKey](BKey.lean) gives uniqueness for a fixed companion and for a movable one. [BKeyState](BKeyState.lean) keeps an online invariant on the remaining mass. An ordinary reply at $i$ takes $\min(S-t-1,c_i,t)$ while reserving $t+1$ for the end. A pending zero or companion reserves another $t$ units of capacity when $S>t+1$. |
| Section 4 | [BDelta](BDelta.lean) gives $J\le K$. [BDeltaPlay](BDeltaPlay.lean) distinguishes the relative time of a query to one designated tail position and the last two queries in a block. The two tail allocations differ only at that designated position. |
| Section 5 | [BCommonTail](BCommonTail.lean) bounds every tail capacity by $t$. [BCommon](BCommon.lean) identifies one common witness pair. [BatchDirection](BatchDirection.lean) proves that the same row is critical in every change. |
| Section 6 | [BatchPair](BatchPair.lean) and [BatchOrigin](BatchOrigin.lean) exclude competing witness pairs. [BatchException](BatchException.lean) forces $t=1,J=0,K=1$ when the original companion is in the witness pair or tail. [BatchBranch](BatchBranch.lean) and [BatchChoice](BatchChoice.lean) pass from one changing transfer to the whole branch. |
| Assembly | [BatchPrefix](BatchPrefix.lean) handles the arbitrary order and the short cases. [BatchBound](BatchBound.lean) proves `Batch.derive`, supplying every field of the intermediate `Bounds` and `Laws` structures, then states the unconditional theorems. |

One simplification in Section 6 is useful when reproducing the argument. Fix the witness split ahead of time. If only the largest entry of the active block remains unasked, send a unit from it to any hidden witness column. If the recipient originally held less than $t$, the first peak falls below threshold. If it already held $t$, the witness sum must have reached $K=t$, and the increase makes the second row fail. [`flip_witness`](BatchDrop.lean) formalizes both alternatives.

## Rechecking the modules

[MODULES.txt](MODULES.txt) gives the dependency order relative to the `adaptivity` directory. Its first 43 entries reproduce the [general proof list](../../general/MODULES.txt). The remaining 46 entries are new. Put the generated object files in one fresh directory on `LEAN_PATH`. Compile each source in order using Lean 4.37.1 with `-j1 -t0 -DwarningAsError=true`, giving `-o` the source's base name with the `.olean` extension in that directory. No third-party library is needed.

The public `#print axioms` checks report only `propext`, `Classical.choice` and `Quot.sound`. The strategy proofs establish existence and permit classical choice on transcripts. They do not supply an efficient solver for deciding which question to ask.
