# A checked upper bound for the two largest months

For two rows and a comparison involving the two largest entries of each
row, a depth-$d$ deterministic decision tree implies a sufficient fixed
list of length at most $d+2$. For $d\ge 2$ and $m\ge d+2$, one such
list consists of the $d+2$ columns of greatest capacity. Ties can be
resolved arbitrarily.

[Bound.lean](Bound.lean) gives the main results in the namespace
`Transfers`. All thirteen modules below use only Lean's `Init` library
and one another.

## Reproduce the check

Use Lean 4.37.1 in this directory. Put compiled modules in a fresh local
directory and make that directory visible to Lean. The following POSIX
shell commands run the full upper-bound proof in dependency order.

```sh
set -eu
lean --version
build=$(mktemp -d)
export LEAN_PATH="$build"
for name in Transfers Adaptive TreeFacts Peaks Selection Witness \
            ScheduleTools Schedule PairTools Joint SoloFork Solo Bound
do
  lean -j1 -t0 -DwarningAsError=true -o "$build/$name.olean" "$name.lean"
done
```

The equivalent PowerShell commands are

```powershell
lean --version
$dir = Join-Path ([IO.Path]::GetTempPath()) ([guid]::NewGuid().ToString())
$env:LEAN_PATH = (New-Item -ItemType Directory -Path $dir).FullName
$modules = 'Transfers','Adaptive','TreeFacts','Peaks','Selection','Witness',
           'ScheduleTools','Schedule','PairTools','Joint','SoloFork','Solo','Bound'
foreach ($name in $modules) {
    lean -j1 -t0 -DwarningAsError=true -o "$dir/$name.olean" "$name.lean"
    if ($LASTEXITCODE -ne 0) { throw "Lean failed on $name" }
}
```

The `#print axioms` checks in [Bound.lean](Bound.lean) each report
`[propext, Classical.choice, Quot.sound]` with Lean 4.37.1. These are
Lean's standard principles of propositional extensionality, classical
choice and quotient soundness. The proofs are kernel checked. There
are no project axioms, admitted steps or native evaluation proofs.

## Formal model

* A first row `x : Row m` assigns a natural number to every coordinate in
  `Fin m`. The public capacity vector is `c`. The predicate `Feasible c R x`
  states the pointwise bounds and the sum constraint. The second row is
  `other c x`, obtained by coordinatewise subtraction. One coordinate
  answer determines the entire column.
* `Above x u` means that two **distinct** coordinates have sum strictly
  greater than the integer cap `u`. For $m\ge 2$ this is the sum-of-the-two-
  largest test. The Boolean function `vote c u v` requires both rows to
  pass. Their witnessing pairs may differ. The intended application has
  $m\ge 3$ positive columns after deletion of zero-total columns. For
  $m<2$ the pair predicate is false by definition.
* `Sufficient c R f q` requires equal decisions on every two feasible
  rows agreeing on the list `q`. Repeated questions count each time.
  `Minimum c R f F` expresses both attainment and a lower bound for
  every sufficient list.
* `Tree.ask` chooses the next subtree using the answer at the queried
  coordinate. `Tree.Solves` and `Tree.Within` test every feasible input
  for correctness and worst-case path length. Unreachable branches
  impose no depth cost. `AdaptiveAtMost` asserts existence of such a
  tree and `AdaptiveMinimum` additionally proves optimality.

## Main results

| Declaration | Scope |
| --- | --- |
| `large_sufficient` | For $d\ge2$, **every** list of $d+2$ distinct columns dominating the capacities of the unasked columns suffices if there is a depth-at-most-$d$ tree. |
| `fixed_from_adaptive` | For all $d$, a depth-at-most-$d$ tree yields a sufficient fixed list of length at most $d+2$. |
| `two_peak_gap` | Given the two minima, $D\le F$ and $F-D\le2$. The first inequality rules out any artifact of truncated natural-number subtraction. |
| `two_peak_optima` | For positive capacities, both minima exist and satisfy these inequalities. The public sum and both integer caps are arbitrary. |

The upper bound does not require optimizing a capacity prefix. If $d\le1$,
the root question, if any, already supplies a fixed list. If there are
fewer than $d+2$ columns, the list of all columns works. Otherwise a
missed transfer among the remaining columns would force a tree to spend
at least $d+1$ questions.

## Where to inspect the proof

| Files | Key argument |
| --- | --- |
| [Transfers.lean](Transfers.lean) | `local_flip` preserves the actual observed values. `sufficient_iff_covers` characterizes sufficient lists for **any** Boolean decision on bounded fixed-sum rows. Under positive capacities `nonedge_equivalence` and `fixed_list_minimum` give $F=m-\max_L \lvert L\rvert$ over nonedge classes. `zero_capacity_example` checks why positivity matters for transitivity. |
| [Adaptive.lean](Adaptive.lean), [TreeFacts.lean](TreeFacts.lean) | Define deterministic trees, prove the shallow-tree case, construct a tree from a sufficient list and establish existence of the adaptive minimum. |
| [Peaks.lean](Peaks.lean), [Selection.lean](Selection.lean), [Witness.lean](Witness.lean) | Define the peak decision, select the large columns, orient a missed transfer and prove that exchanging the rows preserves the query path. |
| [ScheduleTools.lean](ScheduleTools.lean), [Schedule.lean](Schedule.lean) | Prove the two reply rules by induction on trees, including repeated and external questions. A third completion agreeing on all variable columns can force one extra question. |
| [PairTools.lean](PairTools.lean), [Joint.lean](Joint.lean) | Check feasibility and the peak inequality for two free places, then use them when both rows initially fail. |
| [SoloFork.lean](SoloFork.lean), [Solo.lean](Solo.lean) | Treat an already passing second row. The donor may be queried early. The final two places absorb either a positive reserved value or one unit taken from the donor. When the count is tight, reassign a small companion or move one unit from a large hidden companion. |

The search used to decide edge membership in `Transfers.lean` can enumerate
a large integer box. Its role is to make class sizes well-defined and
computable. The upper-bound proof works for arbitrary finite dimensions.
The command sequence here concerns the upper bound for two peak columns.
It does not certify a dataset, the translation of a particular baseline
into caps, a sharpness construction or a bound for larger peak sizes.
