# Checking the fixed-list theorem in Lean

Filmus and Ihringer's swap arguments on a fixed-weight Boolean domain imply the fixed-list formula after grouping bits into columns. [The correspondence and sources](../../evidence/queries/NEIGHBORS.md) distinguish the cost of observing a column from that of observing one bit. The proof below works directly with bounded integer entries.

[Transfers.lean](Transfers.lean) verifies the fixed-list calculation in
[ADAPTIVITY.md](ADAPTIVITY.md). It imports only `Init`. From this directory
run the following commands with Lean 4.37.1.

```sh
lean --version
lean -DwarningAsError=true -t0 Transfers.lean
```

The file prints the axiom dependencies of the four results below. In Lean
4.37.1 each reports `[propext, Classical.choice, Quot.sound]`. These are the
standard Lean principles of propositional extensionality, classical choice
and quotient soundness. All proofs are kernel checked. No project axioms,
admitted steps, native evaluation proofs or external solvers are used.

## What the statements mean

The first row is a function `Fin m → Nat`. A row is feasible exactly when
each entry is bounded by the public capacity at that index and the entries
sum to the public total `R`. Each revealed entry determines its counterpart
in the second row by subtraction from the column total. A decision is any
Boolean function on rows. Its value outside the feasible set is immaterial.

| Declaration in `Transfers` | Result |
| --- | --- |
| `local_flip` | If two feasible rows agree on a list of answers and give opposite decisions, some such pair with those same answers differs by one unit transfer between two unasked columns. |
| `sufficient_iff_covers` | A list determines the decision on every feasible row exactly when it meets every pair of columns admitting a decision-changing transfer. |
| `nonedge_equivalence` | With positive capacities, having no edge is an equivalence relation. It includes equality because a transfer requires two distinct columns. |
| `fixed_list_minimum` | With positive capacities, the shortest sufficient list has length $m-\max_L \lvert L\rvert$ over the equivalence classes $L$. The predicate `Minimum` proves both the lower bound for every list and existence of a list attaining it. |

The first two results allow zero capacities. The proof moves one unit from
a surplus coordinate to a deficit coordinate, reducing the total surplus
by exactly one. For transitivity, a third column can receive first if it
has room and give first if it is full and positive. The checked example
`zero_capacity_example` shows why deleting zero columns matters. With
capacities $(1,0,1)$ and row total one, testing whether the first entry is
one gives an edge between the outside columns and none incident to the
middle column.

A list may contain repetitions, each charged one question. The list of
neighbors of any omitted column must be queried. Conversely, under positive
capacities the neighbors of a column in a largest class form an optimal
list. The empty column set has maximum class size zero by convention.
The search used to make edge membership decidable enumerates the integer
box and can be expensive. The proofs quantify over every finite dimension.

This file concerns the fixed-list side of the argument. The peak-specific
adaptive bound, its sharpness examples and the interpretation of any
empirical table are outside these four statements.
