# Three extra questions with ranks three and four

Split the thirteen capacities **17, 14, 13, 9, 6, 3, 2, 2, 2, 1, 1, 1, 1** into two rows of nonnegative integers. The first row totals 24. The decision is whether its three largest entries sum to at least 24 **and** the second row's four largest sum to at least 39. One question reveals a whole column.

[`Transfers.OrderedGap.thirteen_columns`](RouteThirteen.lean) proves the following four minima unconditionally. Strategies are deterministic. Each question counts, including repeats, and the worst case is over feasible inputs.

| Strategy | Minimum worst-case cost |
|---|---:|
| Choose the next column after every reply, D | 6 |
| Choose one final list after a fixed first list, B₂ | 9 |
| Use one fixed list, F | 9 |
| Read the displayed capacity order from the left, P | 9 |

The shared [`voteN`](../../general/Top.lean) uses strict comparisons. Its arguments 23 and 38 express the two inclusive thresholds.

## A six-question strategy

In a passing first row exactly two of the first five columns are positive. Their capacities must form one of three pairs. The [formal tree](RouteThirteen.lean) starts at capacity 9. If positive, try 13 and then 14 until a positive reply. If 9 is zero, try 17 followed by 6. The three possible successful scans are listed by capacity below.

| Positive pair | Queries up to discovery | Last questions |
|---|---|---|
| 9 and 13 | 9, 13 | Read the 3 and all three 2s. |
| 9 and 14 | 9, 13, 14 | If the observed pair sums to 23, finish the first six columns. Otherwise read all three 2s. |
| 17 and 6 | 9, 17, 6 | Use the same rule as for 9 and 14. |

For the first pair the remaining two or three units must be in a single observed lower column. For either other pair a sum of 22 requires a 2 in one of the three columns of capacity two. A sum of 23 leaves a single unit, which must lie outside the first six columns. Every other pattern fails. The [completion proof](RouteFinish.lean) rejects as soon as no accepting completion remains and proves the budget also on failing rows.

## The general implication

The formalized part of the [unequal-rank construction](../gap/UNEQUAL_RANKS.md) starts with a capacity assignment and a tree certificate. The theorem [`Board.exact_costs`](RouteExact.lean) is in the namespace `Transfers.OrderedGap`. It applies at ranks s + 1 and k, with 1 ≤ s and s + 1 ≤ k. Its assumptions are as follows.

* [`Board`](RouteBoard.lean) partitions the columns into H, Z, O and L of sizes s + k − e, e, q and t respectively, with 1 ≤ e < k, q + e ≥ k and t ≥ k. The capacities in H are at least four, in decreasing order with ties allowed. The other three blocks have capacities three, two and one.
* The core C = H ∪ Z has total capacity S + V with V ≥ 1. The first total and threshold are S + 1, and the second threshold is V. The capacity sum on any s − 1 distinct columns plus six is at most S. Any s + 1 distinct high columns have sum above S + 2. No s distinct high columns have sum exactly S − 2.
* A **route** is an s-element subset of H with capacity sum S − 1 (primary) or S (regular). `Coverage` designates one primary route and requires every high column outside it to lie on some regular route.
* [`Encodes`](RouteForest.lean) requires a path for every route in an ordered forest below the root. Its trace includes earlier siblings tested and skipped. The trace has distinct high positions and length at most s + e, or at most s for a primary route. The support order in a peak witness is immaterial. The tree need not satisfy any decision or cost hypothesis on arbitrary rows.

The conclusion gives **D = q + s + e** and **B₂ = F = P = q + s + k**. [`Board.decreasing`](RouteExact.lean) verifies the capacity order. The general tree-size lemma and potential-based construction of capacities remain in the mathematical argument. Lean proves the implication from the listed data to the minima and checks all the data directly for the thirteen-column example with (s, k, e, q, t, S, V) = (2, 4, 1, 3, 4, 23, 39). The example gives a lower bound of three on the worst-case loss at these ranks.

## Proof outline

1. [RouteSupport](RouteSupport.lean) uses the sum of the two thresholds, one above the entire core capacity, to rule out overlap of the peak witnesses. The capacity inequalities then leave exactly one positive lower column alongside a route. [RoutePass](RoutePass.lean) builds a complementary witness, exchanging a capacity-three column for a capacity-two column if needed.
2. [RouteForest](RouteForest.lean) compiles first-child and next-sibling steps into actual queries. [RoutePlan](RoutePlan.lean) shows that all accepting rows with the same scan replies share the route. They therefore admit a common final list. The formal completion prunes impossible branches. Reading C and O also suffices as a fixed list.
3. [RouteRows](RouteRows.lean) provides accepting adversary inputs. On a transcript shorter than q + s + k, [RouteForce](RouteForce.lean) finds a hidden zero. Moving one unit there from any unqueried entry worth at least two changes the answer. [RouteReserve](RouteReserve.lean) places the two units at the last queried member of Z ∪ O and realizes this adversary on a feasible row.
4. [RouteBatch](RouteBatch.lean) separates two cases. If the first list covers every regular route, the primary route forces all remaining high columns and Z ∪ O. Otherwise a missed regular route position can conceal a deficit, forcing the route and all of O. A hidden unit in L can then move into any unqueried core column outside that route, forcing the rest of C.

## Verification

[MODULES.txt](MODULES.txt) appends twelve modules to the [equal-rank manifest](../triple/lower/MODULES.txt). Paths are relative to the tourism adaptivity directory. Use Lean 4.37.1 in the listed order with a common output directory on `LEAN_PATH`. From each source directory run `lean -j1 -t0 -DwarningAsError=true -o <output>/<Name>.olean <Name>.lean`. The 37 axiom reports in the added modules use only subsets of `propext`, `Classical.choice` and `Quot.sound`.

This AI-assisted formalization uses the existing query models and adapts the support and adversary arguments from the [equal-rank proof](../triple/lower/FORMAL.md). The example is a mathematical construction.
