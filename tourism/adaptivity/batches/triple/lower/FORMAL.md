# When two batches cost two extra questions

The ten capacities are **6, 6, 5, 5, 3, 2, 2, 1, 1, 1**. Split each into two nonnegative integers. The first row totals 11. Ask whether its three largest entries sum to at least 11 and the second row’s three largest sum to at least 15. Each query reveals one column. The two rows may reach their peaks on different sets of columns.

| Strategy | Optimal worst-case questions |
|---|---:|
| Choose each question after seeing all previous answers | 5 |
| Fix the first list, then choose one final list from its answers | 7 |
| Fix one list in advance | 7 |
| Read a prefix in descending order of capacity | 7 |

The Lean theorem [`Transfers.Gap.ten_columns`](GapExact.lean) proves all four numbers using the shared model. [`Transfers.Gap.sharp_three`](GapSharp.lean) combines this family with the [general upper bound](../TriBound.lean). For **every dimension of at least ten**, the smallest uniform additive allowance for two batches over a sequential strategy at common rank three is exactly two. Strategies are deterministic, repeated questions count, and costs are measured on feasible inputs.

The [nine-column proof](../nine/) extends the dimension range at rank three with a separate example. The ten-column construction below continues to apply to the family in the working paper.

## Why five can suffice

Call columns 1 and 2 the block B, columns 3 and 4 the block A, column 5 the gate, and columns 6 and 7 the block O. The last three columns have capacity one. The [classification](GapClass.lean) permits exactly the following assignments to the first row. Omitted entries are zero.

| Inside the first five | One more entry |
|---|---|
| 5, 5 on A | 1 anywhere outside the first five |
| 4, 5 in either order on A | 2 on one member of O |
| 6 on one member of B and 3 on the gate | 2 on one member of O |

Ask the gate first. If positive, read B and O. Otherwise read A. A sum of 10 requires checking that B is empty. A sum of 9 requires checking for a 2 in O. Other sums fail. The [formal tree](GapPlan.lean) also reads O before rejecting other sums, which stays within the same worst-case bound.

Why does the tree need five questions? Consider a passing input of the last kind. Any short correct transcript must have queried each entry worth at least two. Otherwise one unobserved unit could be moved to a hidden zero, producing four positive entries without changing the replies. The adversary puts the zero in the first member of B asked and reserves the two for the last member of O asked. The proof in [GapReserve.lean](GapReserve.lean) realizes these answers on an actual feasible input for each proposed tree.

For two batches, the follow-up list must work simultaneously for all inputs matching the initial answers. [GapBatch.lean](GapBatch.lean) considers whether both members of A are in the initial list. If so, the last pattern forces the gate, B and O as well. Otherwise a possible deficit in an unasked member of A forces the rest of A and O. A spare unasked unit column can then supply a unit to any missed column in B or the gate, changing the decision. In either case fewer than seven queries cannot suffice.

## The family proved in Lean

Use a common rank r ≥ 3 and put n = r − 1. Choose q ≥ n and t ≥ r. The five consecutive blocks have these lengths and capacities.

| Block | Length | Capacity per column |
|---|---:|---:|
| B | n | n + 4 |
| A | n | n + 3 |
| Gate | 1 | 3 |
| O | q | 2 |
| Unit columns | t | 1 |

The first total and threshold are n(n + 3) + 1. The second threshold is n(n + 4) + 3. The shared [`voteN`](../../../general/Top.lean) compares strictly against integer caps one below these counts. The first-row test forces every positive entry into a witness of r positions. [GapInside.lean](GapInside.lean) proves that exactly n are in the first three blocks and one is outside. The second witness uses the remaining r positions in those first blocks.

Under `Transfers.Gap` the main results are

* [`equal_rank_gap`](GapExact.lean) gives D = q + r and B₂ = F = P = q + 2r − 1 for every capacity order with the displayed blocks.
* [`every_dimension`](GapExact.lean) constructs an example for each m ≥ 4r − 2 by choosing t = r and q = m − 3r + 1. The two costs are m − 2r + 1 and m − r.
* [`unavoidable`](GapSharp.lean) proves any uniform additive bound in that dimension must allow at least r − 1 extra queries. The matching universal upper bound used here is specific to rank three.

## Verification and scope

[MODULES.txt](MODULES.txt) lists sources in dependency order, with paths relative to the tourism adaptivity directory. Its first part matches the rank-three upper-bound manifest. The ten appended modules start at [GapBoard.lean](GapBoard.lean). Compile with Lean 4.37.1, writing each module’s named `.olean` into a shared output directory on `LEAN_PATH`. The strict check uses `-j1 -t0 -DwarningAsError=true`. Public theorem checks report only subsets of Lean’s standard `propext`, `Classical.choice` and `Quot.sound`.

Separate AI-assisted work produced the mathematical construction, the shared decision models and rank-three upper bound, and the Lean translation and checks here. Lean checks the implications of those definitions. The capacities are constructed examples. They carry no empirical claim.
