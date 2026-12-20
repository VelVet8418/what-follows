# A Lean proof of the short-draft EFX criterion

[FairDraft.lean](FairDraft.lean) checks the position theorem from the original picking rule, including the allowance for up to $2n-m$ exceptional score rows and a construction showing that this allowance is sharp. It also proves the positive-Borda classifications at $2n$ and $2n-1$ goods and the exact list of six words in a heterogeneous example.

## Reproduce the check

Use Lean **4.37.1**, release commit `6be762c4573d467cf3159beda61a8e74cc269a36`. In the directory containing the file, run

```sh
lean --version
lean FairDraft.lean
```

The repository [pins this version](../lean-toolchain). With the toolchain installed the file needs no project setup, external library, data file or network access. Its only import is `Init`. A successful check exits with status zero. The 14 final `#print axioms` commands report the standard Lean foundations `propext`, `Classical.choice` and `Quot.sound`. The finite instance uses `decide +kernel`, which reduces the proposition in the Lean kernel. No external enumerator supplies a theorem.

## The statement

The principal result is `FairDraft.universal_iff_position_sparse`. For $n<m≤2n$, let $s=2n-m$. When $m≥n+2$, require that at most $s$ agents fail the inequality $a_{i,2}+a_{i,3}>a_{i,1}$ in the note's **one-based** notation. At $m=n+1$ no extra score inequality is required.

Under these assumptions, a word guarantees EFX for every independent strict ranking profile if and only if

1. The first $s$ turns belong to distinct agents who never pick again. Every remaining agent picks twice.
2. Except for the first two-pick agent, each agent with turns $p<q$ satisfies $a_{i,p}+a_{i,q}≥a_{i,1}$.

The file uses **zero-based** indices throughout. In particular, the first two-pick agent is `w (cut n m)`, where `cut n m = 2*n-m`. Her first turn in the note is $s+1$. The numerical condition in Lean compares `A.a i 0` with `A.a i p + A.a i q`. The companion `Form.counts` proves that precisely $2n-m$ distinct agents pick once and $m-n$ pick twice.

### What the types mean

| Lean name | Meaning |
|---|---|
| `Word n` | A function from turn numbers to `Fin n`. Only the first $m$ entries matter. Missing agents and consecutive turns are allowed as inputs. |
| `Perm m` | A bijection on the first $m$ natural numbers, represented with its inverse and extended by the identity outside that interval. |
| `Profile n m` | An independent good-to-rank permutation for every agent. Smaller ranks are better. |
| `Scores α n m` | Fixed, positive, strictly decreasing rows. Only ranks below $m$ constrain the rows. |
| `Sincere` | A run is a turn-to-good permutation. At every turn it assigns the moving agent a best good among all named goods not taken earlier. |
| `Universal` | For every profile, every sincere run, every ordered pair of distinct agents and every removable good of the target, the observer values her own bundle at least as highly as the remainder. |
| `SparseGap` | If $m≥n+2$, a list of at most $s$ labels covers all rows whose second and third scores sum to at most their top score. |
| `PositionTest` | The singleton prefix, the pair positions and the threshold with the first pair exempt. |
| `positionCheck` | An executable Boolean test when score comparisons are decidable. `check_correct_sparse` proves its equivalence to `Universal` under the stated hypotheses. |

The abstract class `Scale` requires a reflexive, transitive comparison, a two-sided additive zero and monotonicity of addition in both inputs. Values are summed in chronological order, which agrees with ordinary additive valuation for numerical rows. The code expresses strict positivity by $0≤x$ and $x≰0$, and strict decrease analogously. The extra inequality uses $a_{i,2}+a_{i,3}≰a_{i,1}$, equivalent to the displayed strict inequality in a total order. The file supplies an instance for natural numbers. Real-valued scores fit the abstract hypotheses through their usual arithmetic laws. The file does not instantiate a particular formal construction of the real numbers.

## Proof map

1. `available_iff` identifies the remaining named goods with the suffix of a run. `run_exists` constructs a sincere run one pick at a time, and `run_unique` proves uniqueness of its picks. `Perm.rank_bound` injects every better rank into the earlier turns, proving `sincere_score_bound`.
2. `universal_iff_observer` connects the full definition to a single observer's ranking after goods are named by pick time. One direction transports valuation and deletion through a permutation. In the other, `realize` supplies the other agents with chronological rankings and realizes the intended run.
3. `present` rules out missing agents. `many_singles` proves that a triple would force more than $s$ singleton agents. One must satisfy the strict score inequality. `Perm.top_three` places her own good first and two target goods next. Deleting the target's third good gives the contradiction in `no_triple`.
4. `singleton_first` and `necessary_form` force the singleton prefix by counting turns. `necessary_score` swaps rank zero with the rank of the first two-pick agent's first good. Both swapped goods have disappeared before the observer moves, so her two ranks remain unchanged.
5. `sufficiency` covers both choices of deletion from a pair and deletion from a singleton. It needs no extra inequality on ranks two and three. `universal_iff_position` is the specialization requiring every row to satisfy the extra inequality whenever $m≥n+2$.

## Additional checked results

**Sharpness.** For every $n+2≤m≤2n$, `Sharp.sharpness` constructs score rows and a universal word that violates the position test. Exactly the labels $0,…,s$ fail the extra inequality. They have scores $3^{m-1-t}$ at zero-based rank $t$ and pick once each at the start. The other labels have scores $2m-t$. They take consecutive pairs except for the last agent, who takes the final three goods. `Sharp.covers_one` and `Sharp.covers_two` handle the largest possible remainders after a deletion. Thus the bound on the number of exceptional agents cannot be raised uniformly even by one.

**Heterogeneous example.** Agents A and B use $(100,64,40,30,20,10)$ and C uses $(10,9,8,7,6,5)$. `Three.classification` proves an equivalence for arbitrary input words. `Three.six_distinct` checks the list and `Three.no_two_rounds` rules out two permutations because turns two and three always coincide in owner. All $3^6$ six-turn prefixes are covered by a closed finite check of the proved positional test. Exactly the following prefixes pass, regardless of how `Word n` is extended beyond the sixth turn.

```text
ABBACC   ABBCAC   ABBCCA
BAABCC   BAACBC   BAACCB
```

**Positive Borda.** For all $n≥2$, `Borda.even` proves that at $m=2n$ each agent occurs once in each half. For zero-based turns $p<q$ the extra requirement is $p≤2n-q$. The one-based label assigned in reverse second-half order is $2n-q$, so the first one-based turn is at most that label plus one. `Borda.odd` proves that at $m=2n-1$ the initial agent picks once and all remaining pairs satisfy $p+q=m$ in zero-based notation. Both are if-and-only-if results.

## Scope

The proof concerns complete pairwise comparisons, independent strict rankings and one deletion from the target. `Sharp.sharpness` is part of that proof. `Form.counts` counts agents by bundle size. Counting labelled words in general, including the Borda counts and shifted product, requires separate arguments. The general dynamic program, two-type construction, proposed complexity reduction and Python implementations are outside Lean's scope. See the [paper](../notes/draft/drafts.tex) and [finite checks](README.md#reproduce-the-checks).

The executable `positionCheck` filters all $m$ turns for each agent, taking up to $O(nm)$ label checks. The $O(m+n)$ decision bound in the paper assumes validated rows and a single grouping pass. No runtime bound is formalized. Lean also makes no claim about priority, external references or behaviour in a deployed allocation process.
