# 移动一晚，哪一批最有用？ · Moving one night changes the value of a batch

只改第三和第四个月。两组总数仍为 **19、33**，各自最忙三个月的达标门槛仍为 **18、28**。每一行都需要逐次问 5 次才有把握。可是一封信能问多个月时，同样的 5 问预算有时要三封信，有时要四封。

| Monthly totals A–H | Pass / feasible | 1 batch | 2 | 3 | 4+ | Best first column at cost 5 |
|---|---:|---:|---:|---:|---:|---|
| 14 11 **11 7** 4 2 2 1 | 305 / 55,012 | 7 | 7 | **5** | 5 | D |
| 14 11 **10 8** 4 2 2 1 | 279 / 56,767 | 7 | 7 | **6** | 5 | D |
| 14 11 **9 9** 4 2 2 1 | 241 / 57,352 | 7 | 6 | **5** | 5 | A, C, D, E |

The two rows each have slack. A pass allows at most one night outside the first row's busiest three months and at most five outside the second row's own busiest three. Each query reveals both entries in one month. Each batch is chosen before seeing the answers to that batch. All costs above are worst-case optima.

[108 direct tests](data/strict-replays.csv) · [13 representatives](data/strict-classes.csv) · [825 formulas for passing rows](data/strict-forms.csv) · [Solver](strict_family.py) · [Lean transfer theorem](formal/PositiveTable.lean) · [Lean certificate proof](formal/StrictFamilyCert.lean)

## A family with no capacity limit

Choose any nonnegative integers $p,t,e$. The capacities in displayed order and the first total are

$$
c=(12+2p+t+e,\ 9+p+t+e,\ 9+p+t,\ 7+p+e,\ 4,\ 2,\ 2,\ 1),\qquad R=17+2p+t+e.
$$

Put $S=\sum_i c_i-R$, $U=R-1$ and $V=S-5$. Each feasible first row is an integer vector $0\le x\le c$ of sum $R$. The second row is $y=c-x$. The two top-three tests are inclusive.

| Range | Passing rows | Minimum costs for 1, 2, 3, 4, 5+ batches | Minimum batches to reach 5 | Largest minimum certificate |
|---|---:|---|---:|---:|
| $e=0$ | 305 | **7, 7, 5, 5, 5** | 3 | 4 |
| $e=1$ | 279 | **7, 7, 6, 5, 5** | 4 | 4 |
| $e\ge2$ | 241 | **7, 6, 5, 5, 5** | 3 | 4 |

For the comparison at the top take $p=0$ and $t+e=2$. More generally hold $p$ and $t+e\ge2$ fixed, and set $e$ successively to 0, 1 and 2. Each step moves one unit of capacity from C to D. All totals and thresholds remain unchanged. The cost at three batches rises and then falls. The two-batch penalty disappears in part on the second step.

The proof uses mathematics and finite calculations. Lean verifies the general transfer below and the certificate cost for the entire family. The enumeration of passing rows, the checks connecting parameters to representatives and the thirteen game solutions use Python. The [first member](STRICT_EIGHT.md) also has a direct Lean proof of all its batch costs. The family gives examples. It does not classify all eight-column ledgers.

## Why only the passing rows are needed

For each column record which passing entries are equal, which differ by one with direction, and which touch zero or capacity. Suppose a common set of row indices lists all passing rows in two games and these relations agree. The games can have different capacities, totals and numbers of failing rows.

1. A query partitions the passing indices by equality in that column. Any response with no passing completion is already decided.
2. At a transcript that has a passing completion, a failure is possible exactly when some matching passing row admits a legal one-unit move between two unread columns to a failing row. In one direction the two rows give the same replies. For the converse, move from a passing completion toward a failing one by transferring a unit at a time from a surplus to a deficit. The first change of label gives the move.
3. The endpoint flags tell whether that move is legal. The successor and equality relations tell whether its destination is listed among the passing rows. Thus the two games agree on which transcripts still need work.
4. Induct on the number of remaining batches, using the same next list in both games. The proof permits empty lists, repetitions and arbitrary Boolean labels.

[PositiveTable.lean](formal/PositiveTable.lean) proves the statement for every budget and every number of batches. It also covers duplicate indices for a passing row. The proof uses [local_flip](../../Transfers.lean). The argument preserves possible choices for the first column as well.

## Enumerating the positive table

Let $I,J$ be witnessing triples for the first and second rows. Any column in neither triple contributes its full capacity to the two outside sums, whose combined budget is six. Every set of four columns has capacity at least nine. Hence at most three columns are uncovered, so $|I\cap J|\le1$. All uncovered capacities are constant since the first four are at least seven.

Choose the first-row entries outside $I$ with sum at most one. This fixes the second-row contribution on the uncovered columns. Choose the second-row entries on $I\setminus J$ with sum at most the unused part of five. These choices determine the first row except possibly at the one shared position. If there is a shared position, its value is forced by $R$. Check that value against zero and capacity. Otherwise the already specified entries must sum to $R$.

Each resulting entry is an affine form in $p,t,z$, with $z=\max(0,e-2)$. Work separately with $e=0$, $e=1$ and $e=2+z$. A nonnegative constant with all slopes nonnegative proves a weak inequality throughout an orthant. A negative constant with all slopes nonpositive refutes it throughout. The program rejects any undecided case. It checks both signs for an equality.

| Branch | Candidates after outside budgets and entry bounds | Always feasible | Impossible | Distinct passing forms |
|---|---:|---:|---:|---:|
| 0 | 4,540 | 467 | 4,073 | 305 |
| 1 | 4,540 | 431 | 4,109 | 279 |
| 2 | 4,540 | 349 | 4,191 | 241 |

Different triples can witness the same pass. Identical tuples of affine forms are retained once. Direct enumeration at the representatives checks that distinct tuples do give distinct rows there, and the column comparisons below preserve this distinction.

## Why thirteen games suffice

In each case $p$ is free and represented by zero. Split the other coordinates as follows.

| Branch | Classes | Count |
|---|---|---:|
| 0 | $t=0$ or $t\ge1$ | 2 |
| 1 | $t=0$, $t=1$ or $t\ge2$ | 3 |
| 2 | Put $z=e-2$. Swap C and D if needed so that $t\ge z$. Use $z=0$ or $z\ge1$ and $t-z=0,1,2$ or $\ge3$. | 8 |

For branch 2 the swap exchanges $t,z$ and leaves the other six columns and both totals unchanged. Take the least allowed value for every free coordinate. Rewrite each affine entry as its value at this representative plus slopes times nonnegative increments. In each column include the two endpoints and sort the distinct forms by value there. The program checks each consecutive gap. Its constant is positive and its slopes are nonnegative. If the constant is one, all slopes must vanish. Nonconsecutive values differ by at least two. These tests imply exactly the equalities, directed unit differences and endpoint flags needed for the transfer.

[Direct reply partitions](check_rounds.py) solve all 13 representatives using all **960,001** feasible setting–row pairs, including **3,375** passes. The solver rejects four sequential questions and tests every batch budget until it finds the optimal costs. A strategy with five sequential questions needs at most five nonempty batches, so later costs are fixed.

## Why four columns of evidence are sometimes necessary

Use the passing first row

$$
x=(0,0,6+p+t,6+p+e,4,0,0,1).
$$

Consider each of the four moves C to G, D to F, E to B, H to A separately. Move one unit each time, starting from $x$. The first three create a fifth positive entry, impossible with first slack one. The last reduces the second peak by one below its cutoff. The four pairs are disjoint, so a certificate must read at least four columns. The [sparse support bound](formal/StrictEightCert.lean) gives four for every row, even when the label is false. [StrictFamilyCert.lean](formal/StrictFamilyCert.lean) checks the two bounds for all three parameters.

## Reproduce

From this directory use Python 3.10+ with assertions enabled. No network or third-party packages are needed.

~~~sh
python -B strict_family.py
python -B strict_family.py --full --jobs 3
python -B strict_family.py --case 1000000 1000000 1000000
~~~

The second command directly solves all 108 triples $0\le p\le2$, $0\le t,e\le5$, including all 13 representatives. It matches every passing row with the formulas and checks **27,864 passes in 13,876,461** parameter–row pairs. Some triples permute the columns. After sorting capacities and retaining the totals and cutoffs, there are **90** distinct settings with **23,526 passes in 11,597,400** setting–row pairs.

The last command evaluates formulas at $p=t=e=1{,}000{,}000$. It gives **241** passing rows among **705,008,257,531,162,538,452** feasible rows. The denominator uses [inclusion–exclusion](ladder_counts.py). It was not enumerated. The batch costs for this input are taken from its class.

From the repository root, `python -B tools/check.py --track proofs --proofs-only --lean lean` checks the Lean modules with Lean 4.37.1. Independent review of the parameter reduction and a second implementation of the enumeration are welcome.
