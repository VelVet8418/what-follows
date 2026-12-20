# The sharp saving for two peak lengths

Let the rows use peak lengths $h,k\ge2$, and set $p=\max(h,k)$.
For every nonincreasing ordering of the positive column totals,
including every way to resolve ties, the checked bound is

$$
D\le F\le P\le D+p.
$$

Here $D$ is the minimum worst-case depth of a deterministic tree, $F$
the minimum length of a sufficient fixed list and $P$ the shortest
sufficient prefix in the chosen order. **For every $m\ge 1+3p$, the
largest possible value of $F-D$ at that size is exactly $p$.** The
upper bound also applies at smaller sizes. The matching construction
makes no assertion about the smallest size at which equality is possible.

The [mathematical proof](../SHARP_BOUND.md) explains the reply rules.
[RankBound.lean](RankBound.lean) and [RankSharp.lean](RankSharp.lean)
state the main results. All declarations below are in `Transfers`.

| Declaration | What Lean checks |
| --- | --- |
| `prefix_sufficient_of_order` | Given any correct tree of depth at most $d$, take the first $d+p$ columns in any capacity order, or all columns if the list is shorter. Equal answers on this prefix force equal decisions. |
| `largest_sufficient` | The same conclusion for the specific list returned by the computable function `largestColumns`. |
| `rank_optima` | All three optima are attained, and the four-term bound holds. |
| `rank_gap` | Given the fixed and adaptive minima, $D\le F$ and $F-D\le p$. |
| `Match.exact_family` | An explicit family with positive capacities, two positive row totals and the stated optimal budgets when $h\le k$. |
| `matching_ranks` | The construction works in either order of the two peak lengths. |
| `best_rank_constant` | For any natural $n$ and each $m\ge1+3p$, all instances at that size satisfy $F-D\le n$ if and only if $p\le n$. |

[RankCertificates.lean](RankCertificates.lean) also checks the three costs on the **same example**. The theorem `matching_measures` has fixed minimum $1+p+q$, adaptive minimum $1+q$ and largest shortest certificate $\min(h,k)$, for every $q\ge p$. In the construction with the shorter peak in the first row, any $\min(h,k)$ positive first-row entries suffice. Every passing table needs that many (`Match.passing_exact`). The proof exchanges the rows for the reverse order.

## Model and scope

The shared [row model](../Transfers.lean) uses a function `Fin m → Nat`
for the first row. Every vector within its coordinate bounds and with
the prescribed sum is feasible. The second row is the complement in
the column totals. The [tree model](../Adaptive.lean) counts every
question, including repeats, and imposes the depth limit on feasible
inputs. A query reveals one whole column.

[Top.lean](Top.lean) defines `AboveN x h u` by existence of a list of
exactly $h$ distinct positions with sum strictly above the integer cap
$u$. This is equivalent to the top-$h$ test for $h\le m$. The two rows
may use different positions. The intended problem has $h,k<m$. An
oversized witness list cannot exist, so the formal test for a row with
rank greater than $m$ is false. The theorem `voteN_two` proves equality
of the two-column specialization and the [direct pair test](../Peaks.lean).

The upper bound allows arbitrary public first-row totals and integer
caps. The sharpness theorem quantifies over $0<R<\sum c_i$. Positive
column totals are an explicit hypothesis. The formalization concerns
integer tables and deterministic whole-column queries. It makes no
empirical claim about the data used to motivate the problem.

## Matching examples

Set $a=\min(h,k)$ and choose any $q\ge p$. In order, the capacities are
one $2a$, $p$ copies of $a+1$, $q$ copies of $a$ and $p$ copies of $1$.
[MakeFamily.lean](MakeFamily.lean) gives this array as
`Match.matching_capacity a p q`. When the first row has the shorter rank,
use $R=a(a+1)$, $u=R-1$ and $v=p(a+1)-1$. Exchanging the two rows also
exchanges the caps and replaces $R$ by $\sum c_i-R$.

The tree asks the distinguished column first. On zero it asks the
$p$ high columns. On a full answer it asks the $q$ candidates. Other
answers terminate at once. [Classify.lean](Classify.lean) checks the
passing types and [FixedExample.lean](FixedExample.lean) proves the
fixed optimum. The general gap bound then supplies the matching lower
bound on adaptive depth.

| Number of columns | Fixed optimum | Adaptive optimum | Saving |
| --- | --- | --- | --- |
| $1+2p+q$ | $1+p+q$ | $1+q$ | $p$ |

For instance, $h=3,k=4,q=4$ gives thirteen columns, budgets nine and five,
and a saving of four. The same budgets hold when the rows are exchanged.

## Reproduce

Use Lean **4.37.1** from the parent `adaptivity` directory. The only
library import is `Init`. [MODULES.txt](MODULES.txt) lists the seven
shared modules followed by the 36 modules here in dependency order.
The paths in that file are relative to `adaptivity`. Use a single fresh
build directory. Each source directory serves as its own module root.

The following commands work in a POSIX shell.

```sh
set -eu
lean --version
build=$(mktemp -d)
export LEAN_PATH="$build"
while IFS= read -r src
do
  root=$(dirname "$src")
  name=$(basename "$src" .lean)
  lean -j1 -t0 -DwarningAsError=true -R "$root" -o "$build/$name.olean" "$src"
done < general/MODULES.txt
```

The equivalent PowerShell commands are

```powershell
lean --version
$dir = Join-Path ([IO.Path]::GetTempPath()) ([guid]::NewGuid().ToString())
$env:LEAN_PATH = (New-Item -ItemType Directory -Path $dir).FullName
foreach ($line in (Get-Content -LiteralPath 'general/MODULES.txt')) {
    $src = Get-Item -LiteralPath $line
    $out = Join-Path $dir ($src.BaseName + '.olean')
    lean -j1 -t0 -DwarningAsError=true -R $src.DirectoryName -o $out $src.FullName
    if ($LASTEXITCODE -ne 0) { throw "Lean failed on $line" }
}
```

The `#print axioms` checks in both main files report
`[propext, Classical.choice, Quot.sound]`. These are Lean's standard
principles of propositional extensionality, classical choice and quotient
soundness. No project axioms, admitted steps, native evaluation proofs
or external solvers are used. The general decision function uses a
classical truth value for its existential witness test. The proof does
not require an efficient implementation of that test.

## Guide to the upper bound

| Files | Role |
| --- | --- |
| [Prefix](Prefix.lean), [WitnessN](WitnessN.lean), [Parts](Parts.lean) | Find an adjacent decision-changing transfer, orient the failing row and count the exclusive parts of the witnesses. |
| [PlayDefs](PlayDefs.lean), [Strategies](Strategies.lean), [Ordered](Ordered.lean), [Product](Product.lean) | Verify the reply rules against arbitrary trees. An independent pair of sets can force the sum of two costs. |
| [SinglePlay](SinglePlay.lean), [SingleEmpty](SingleEmpty.lean), [SingleProduct](SingleProduct.lean) | Handle a second row that already passes, including an empty set of large columns outside both witnesses. |
| [JointN](JointN.lean), [JointRich](JointRich.lean), [JointSparse](JointSparse.lean), [Mass](Mass.lean) | Handle two failing rows, redistributing only within the permitted bounds. The callback for a reduction to one failing row is discharged by `singleN` in [RankBound](RankBound.lean). |
| [SmallEndpoint](SmallEndpoint.lean), [Uniform](Uniform.lean) | Treat a small transfer endpoint and the remaining equal-capacity case. |
