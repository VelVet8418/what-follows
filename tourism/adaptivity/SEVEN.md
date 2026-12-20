# How two adaptive questions are saved

[SevenMonths.lean](SevenMonths.lean) proves the entire example family in
[ADAPTIVITY.md](ADAPTIVITY.md) for every integer $q\ge 2$.
It uses only Lean 4.37.1 and `import Init`.

| Quantity | All $q\ge 2$ | Seven months, $q=2$ |
| --- | --- | --- |
| Months | $q+5$ | 7 |
| Minimum fixed list $F$ | $q+3$ | 5 |
| Minimum worst-case adaptive depth $D$ | $q+1$ | 3 |
| Largest minimum certificate $\max_x C(x)$ | 2 | 2 |

In namespace `Adaptive`, `family_exact` proves all three threshold equivalences
for **every** budget $n$. For example, `AdaptiveAtMost q n ↔ q + 1 ≤ n`
includes an upper bound and rules out all smaller budgets. The theorem
`seven_months` specializes them to $q=2$. Theorems `optimal_budgets` and
`gap_two` establish existence of the optima and $F-D=2$.

## What is checked

* **Tables.** `Month q` has three large months $A,B,C$, $q$ candidates and
  two unit months $U,V$. The monthly totals are $4,3,3$, then $q$ copies
  of $2$, then $1,1$. Theorems `months_nodup` and `mem_months` verify the
  enumeration. `Feasible` ranges over every natural-valued row $x$ within
  the column bounds and of total six. The other row is $c-x$ and its total
  is $2q+6$ by `other_total`.
* **Decision.** Each row needs a pair of distinct months summing to more
  than five. Each row can use its own pair. The theorem `pass_iff` proves
  that a passing first row fills $B,C$ or fills $A$ and one candidate.
  The remaining entries are zero by `outside_pair`.
* **Fixed list.** `fixedList` asks everything except $U,V$. In any shorter
  list, at least three months remain hidden. One can be positive on some
  passing row. At least one other is empty on that row. Moving a unit
  between them preserves the answers and flips the decision. This is
  formalized in `hidden_positive` and `fixed_lower`.
* **Adaptive upper bound.** The explicit tree `decisionTree` asks $A$ first.
  On zero it checks $B,C$. On four it scans candidates until it finds a two.
  Other values give an immediate negative answer.
* **Adaptive lower bound.** A tree can repeat questions. Each answer selects
  the next subtree and only paths on feasible tables count towards the depth.
  The adversary replies four at $A$ and zero elsewhere. The full answer
  script is infeasible, so `Tree.eval_of_prefix` uses just the first $n$
  questions, or the shorter path if it ends earlier. A feasible completion
  terminating within $n$ steps has the same output. For $n\le q$,
  `script_ambiguous` finds a passing completion and proves that those
  observations cannot certify it. An unasked candidate permits a passing
  row with $A$ full. If every candidate was asked, the list contains only
  candidates, leaving $B,C$ available. The theorem `adaptive_lower` applies
  this argument to every correct deterministic tree.
* **Certificates.** On any feasible table, any two distinct positive first-row
  entries suffice. A passing completion must spend all six units there, which
  determines the entire row. Otherwise all completions fail. This argument
  is checked in `positive_pair_certifies`. The theorem `certificates_lower`
  shows that every passing row needs two observations.
* **Shares.** The baseline rows start at $3,2,1$, have candidate values zero
  and two respectively, and have zeroes at $U,V$. Theorems `baseline_total`,
  `baseline_peak`, `aggregate_peaks` and `same_aggregate_total` certify the
  row totals, both baseline peaks of five and the aggregate fall from ten to
  seven at a common total of $2q+12$. The theorem `shares_on_every_table`
  verifies the strict share comparisons by cross multiplication.

The scope is the sharpness family with two peak months. The universal upper
bound over arbitrary capacities and caps is a separate statement.

## Reproduce

Run in this directory with Lean 4.37.1 on the command path.

```text
lean --version
lean -j1 SevenMonths.lean
```

The file ends with eight `#print axioms` checks. All report only
`propext`, `Classical.choice` and `Quot.sound` on Lean 4.37.1.
No local axioms, proof placeholders, native decision procedures or external
generators are used.
