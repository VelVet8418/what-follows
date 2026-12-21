# Help formalize the long-prefix proof

The [paper proof](../../LONG_PREFIX.md) gives a two-batch strategy for arbitrary ranks when the shortest sufficient prefix reaches the sum of the ranks. The [short-prefix upper bound](../SHORT_FORMAL.md) and the [rank-three upper bound](../../../triple/FORMAL.md) already have Lean proofs. **The general long-prefix proof is open for formalization.** The two Lean files here define propositions and run `#check`. A successful build verifies that the statements are well typed. It leaves the proofs open.

## Start with a common allocation

[Try the snowbound inn](https://velvet8418.github.io/what-follows/inn.html?lang=en) · [Claim a step and check a proof](../../../../../../PROOFS.md) · [What changes with three reports](../../inn/README.md)

The separate [integer allocation criterion](../../inn/InnCriterion.lean) proves that exact minimal covers characterize universal sharing. The connection to Gurvich's 1977 Boolean result is explained in the [source note](../../inn/README.md#where-the-1977-criterion-enters). P01 still asks for a proof of the precise two-list statement in its own seven-module environment.

The first suggested theorem is `common_allocation` of type `Transfers.Higher.Community.CommonAllocation` in [AllocationTarget.lean](AllocationTarget.lean). Its proof can be developed independently of the decision-tree arguments. The [seven-file manifest](ALLOCATION_MODULES.txt) includes the target itself.

Take two lists $A,B$ of distinct positions of the same length, allowing arbitrary overlap. Each capacity on their union is at least $t$, and

$$
|A|t\le N\le\min(c(A),c(B)).
$$

Find a single row $x$ with $t\le x_i\le c_i$ on the union and $x(A)=x(B)=N$. A single row ensures that a query at a shared position receives the same answer for either choice. Section 5 uses this with lower bound $T_*$ and total $S$.

A useful way to organize the proof is to split both lists into their intersection $I$ and exclusive parts of size $n$. The two exclusive parts may differ in their capacities. Assign the common part total

$$
b=\min(c(I),N-nt).
$$

Show that $|I|t\le b$ and that $N-b$ fits each exclusive part, with lower bound $nt$. Apply `Transfers.allocate_bounded` from [MassTools.lean](../../../../general/MassTools.lean) to each of the three disjoint blocks. Its final conclusion preserves the existing row off the block being filled. `List.filter_append_perm` can supply a partition. Equality of the two intersection lists up to permutation suffices.

A proof should cover the cases $A=B$, disjoint lists, empty lists, and either endpoint of the allowed interval for $N$. [HigherPacking.lean](../HigherPacking.lean) shows a related construction when the two sets differ in one position and the lower bound is two.

## Other independent entry points

[LongTargets.lean](LongTargets.lean) defines four propositions in the same namespace. The [second manifest](MODULES.txt) contains the 116 modules needed for that file, including [HigherShort.lean](../HigherShort.lean).

| Proposition | What to prove | Starting point |
|---|---|---|
| `ExactBudget` | If a tree has depth at most $d$ and $d+\max(h,k)\le P$, then $P=d+\max(h,k)$ and $d$ is optimal. | Apply `prefix_sufficient_of_order` to that tree and to any competing depth bound. Use the minimality field of `PrefixMinimum`. |
| `FromBoundary` | Assuming `OneOmission`, prove `TwoBatchBound`. | Obtain a sorted order with `Batch.sorted_exists`. Use `rank_optima` and identify its depth with the given minimum. For $P<h+k$ apply `short_prefix_gap`. For $P<D+\max(h,k)$ ask the prefix. In the remaining case apply `BatchChoice.cost`. |
| `OneOmission` | If $P=D+\max(h,k)\ge h+k$, find a column $b$ among the first $h+k-1$ that can be omitted from the first $P-1$ and followed by either $b$ or $P$. | This is the main project, divided below by section of the paper. |
| `TwoBatchBound` | With positive capacities, feasible margins and $2\le h,k<m$, give a two-batch upper bound of $D+\max(h,k)-1$. | Combine proofs of `FromBoundary` and `OneOmission`. The lower bound $D\le B_2$ is already available through `adaptive_of_two_batch`. |

`FromBoundary` can be proved before the main project. The boundary result enters as an explicit premise of an implication. The prefix theorems are in [RankBound.lean](../../../../general/RankBound.lean), the cost conversion is in [BatchChoice.lean](../../../formal/BatchChoice.lean), and the model is in [TwoBatch.lean](../../../formal/TwoBatch.lean). The Lean caps $u,v$ are strict, corresponding to thresholds $U=u+1,V=v+1$.

## Dividing the boundary argument

Use the paper's notation $E,p,L$ for the first $P-1$ columns, the next one, and the nonempty tail. Put $g=P-h-k$. Until Section 2 establishes the failing rank, the depth identity is $D=g+\min(h,k)$. Reversing rows also exchanges the ranks, caps and row totals.

| Section | Suggested result to hand to the next section | Relevant Lean sources |
|---|---|---|
| 1. Boundary transfers | Normalize a transfer between $p$ and **any** column of $L$. Keep the original minimum and a second-row witness from failure. Separately prove the exact feasibility test (1) for normal configurations. | [HigherExchange](../HigherExchange.lean), [TriJump](../../../triple/TriJump.lean), [TriBuild](../../../triple/TriBuild.lean) |
| 2. Witness mass and orientation | Prove $\min(J,K)\le t$, then $K\le t$, then $h\le k$ for the failing row. The list on the witness needs $k-2$ initial replies before its two alternative endings. | [TriKeyBound](../../../triple/TriKeyBound.lean), [TriCharge](../../../triple/TriCharge.lean) |
| 3. Competing witnesses | Prove uniqueness among eligible witnesses avoiding fixed large positions, plus gap (3) against $p$. Include the $g=0,\ k=2$ adjustment. | [TriUnique](../../../triple/TriUnique.lean), [TriDuel](../../../triple/TriDuel.lean) |
| 4. Residual mass | Prove the failure criterion (5) and $J\le K$ using a reply rule that remembers whether a tail question preceded the penultimate block question. | [TriDeltaTrace](../../../triple/TriDeltaTrace.lean), [TriDelta](../../../triple/TriDelta.lean) |
| 5. Common witness | Prove the tail bound, synchronize the companion assignments via `CommonAllocation`, and obtain a unique witness for each possible orientation inside the first $h+k-1$ positions. | [TriTail](../../../triple/TriTail.lean), [TriSync](../../../triple/TriSync.lean), [TriSwitch](../../../triple/TriSwitch.lean) |
| 6. Original transfer | Exclude witnesses meeting an arbitrary fixed subset containing all companions above the original minimum. Prove the restriction (8) for external companions. | [TriOriginExclude](../../../triple/TriOriginExclude.lean), [TriOriginException](../../../triple/TriOriginException.lean) |
| 7. Single follow-up | Choose one $b$ valid for both row names. Establish `DecidesOn` for every feasible completion on a branch, including the replacement of $b$ by $p$ when $\rho>0$. | [TriDecide](../../../triple/TriDecide.lean), [TriChoice](../../../triple/TriChoice.lean) |

The `Tri` files implement rank three. Their general reply machinery in [TriGame.lean](../../../triple/TriGame.lean) and [TriTrace.lean](../../../triple/TriTrace.lean) is independent of the ranks. Be careful with the adjacent endpoints of a `Frame` in [Top.lean](../../../../general/Top.lean). Its tail condition can fail for a transfer to an arbitrary later column, which Section 7 needs. The generic relation `Batch.Boundary` in [BatchBase.lean](../../../formal/BatchBase.lean) expresses the latter case.

## Rechecking and contributing a proof

Use Lean 4.37.1 and its bundled libraries. Choose one manifest above. Paths are relative to the `adaptivity` directory. Start with an empty output directory on `LEAN_PATH` and run one invocation per source in the listed order.

```text
lean -j1 -t0 -DwarningAsError=true -R <source-directory> -o <output-directory>/<stem>.olean <source-file>
```

A proof can live in a separate file importing `AllocationTarget` or `LongTargets`. Keep its statement identical to the chosen proposition. Include a `#print axioms` report for each completed theorem and list any new imports needed to reproduce the build. The existing checked results use only `propext`, `Classical.choice` and `Quot.sound`. If a proof exposes an error in the statement or paper, a concrete counterexample identifying the affected step would also be useful.
