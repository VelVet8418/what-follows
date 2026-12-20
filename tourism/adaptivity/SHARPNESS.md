# Sharpness for every size from seven months on

For each fixed $m\ge7$, **two** is the smallest uniform upper bound on
$F-D$ in the two-row, two-peak model. This holds with positive monthly
totals, positive totals in both rows, and arbitrary integer caps.

[Sharpness.lean](Sharpness.lean) proves this statement as
`Transfers.best_two_peak_constant`. For each such $m$ and every natural $k$,
it proves that all instances of size $m$ satisfy $F-D\le k$ if and only if
$2\le k$. The upper direction invokes `Transfers.two_peak_gap` from
[Bound.lean](Bound.lean). For the lower direction it sets $q=m-5$ and
applies `Transfers.sharp_family` in the very same definitions.

## The instances

Use capacities $4,3,3$, then $q$ copies of $2$, then $1,1$. The row totals are
$6$ and $2q+6$. Both integer caps are five.

| $m$ | $F$ | $D$ | $\max_x C(x)$ |
| --- | --- | --- | --- |
| $q+5$ for $q\ge2$ | $q+3$ | $q+1$ | $2$ |
| $7$ | $5$ | $3$ | $2$ |

[SevenMonths.lean](SevenMonths.lean) proves the optimal budgets on the
named months. It permits every bounded natural-valued first row summing
to six. To pass, that row must fill both threes or fill the four and
one candidate of capacity two. The explicit tree asks the four first.
On zero it checks the two threes. On four it looks for a full candidate.
Other answers immediately rule out both types.

The lower bound uses replies of four at the first month and zero elsewhere.
The complete script is infeasible. The proof works with the first $n$
queries of the script, allowing an earlier leaf. For every $n\le q$,
those replies admit both a passing and a failing completion. This makes
a worst-case bound of $n$ impossible even when only feasible paths count.
For certificates, any two distinct positive entries determine the decision.
A passing completion must spend all six units in those two places.
Every passing table needs both observations.

The same source verifies a baseline with row peaks of five and an aggregate
peak falling from ten to seven at a common annual total. Its theorem
`Adaptive.shares_on_every_table` checks the share comparisons by cross
multiplication on every feasible table.

## How the models agree

`Transfers.Ranking.ofList` turns a duplicate-free exhaustive enumeration
into inverse maps between labels and indices in `Fin m`. The instance
`Transfers.monthRank` uses the original order of the months.
The following declarations in `Transfers.Sharpness` verify the translation.

| Declaration | Preserved property |
| --- | --- |
| `feasible_iff` and `vote_iff` | Column bounds, the first-row total, and both strict peak tests |
| `certifies_iff` and `sufficient_iff` | Observed answers and the decisions they force on all completions |
| `indexed_run` and `named_run` | Output and the full path, with repetitions, for trees translated in each direction |
| `adaptive_iff` | Existence of a correct deterministic tree within any given budget |

`Transfers.sharp_seven_months` uses the explicit capacity vector
`sharpCapacity 2`. The theorem `Transfers.sharp_certificates` verifies
the certificate threshold in indexed coordinates. Optimal fixed and
adaptive budgets are expressed by `Minimum` and `AdaptiveMinimum`,
which include attainment.

## Reproduce

Use Lean 4.37.1. First build [Bound.lean](Bound.lean) and its dependencies
using the [upper-bound instructions](FORMAL.md). Keep the same shell
and the same single build directory in `LEAN_PATH`. Then run these commands
in the directory containing the source files.

```sh
lean -j1 -t0 -DwarningAsError=true -o "$LEAN_PATH/SevenMonths.olean" SevenMonths.lean
lean -j1 -t0 -DwarningAsError=true Sharpness.lean
```

The equivalent PowerShell commands are

```powershell
lean -j1 -t0 -DwarningAsError=true -o "$env:LEAN_PATH/SevenMonths.olean" SevenMonths.lean
if ($LASTEXITCODE -ne 0) { throw "SevenMonths failed" }
lean -j1 -t0 -DwarningAsError=true Sharpness.lean
if ($LASTEXITCODE -ne 0) { throw "Sharpness failed" }
```

The four `#print axioms` checks in [Sharpness.lean](Sharpness.lean)
report only `propext`, `Classical.choice` and `Quot.sound`. These files use
Lean's `Init` library and the local proof modules. The optimal constant
here concerns exactly two peak months per row.
