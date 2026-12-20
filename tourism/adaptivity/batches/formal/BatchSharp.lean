import BatchSharpCert

/-!
# The best two-batch loss at every dimension

For q+4 columns the family below needs q+3 questions in two batches
and q+2 with unrestricted adaptivity. The upper strategy for q+2 uses
a fixed batch of length q followed by two singleton batches.
-/

namespace Transfers

variable {m q D B n : Nat} {c : Row m} {R : Nat} {u v : Int} {f : Row m → Bool}
  {order : List (Fin m)}

namespace BatchSharp.Family

variable {A b C E : Fin m} {G : List (Fin m)} (fam : Family c q A b C E G)
include fam

/-- The two-batch lower bound and the general one-question theorem
    supply the matching lower bound for unrestricted trees. -/
theorem adaptive : AdaptiveMinimum c 5 (vote c 4 5) (q + 2) := by
  refine ⟨fam.upper, ?_⟩
  intro n ok
  have := fam.expensive.1.2 _ (two_batch_from_adaptive fam.pos ok)
  omega

/-- Since the fixed minimum is m-1, every order has this prefix minimum. -/
theorem prefix_minimum (perm : order.Perm (List.finRange m)) :
    PrefixMinimum c 5 (vote c 4 5) order (q + 3) := by
  have length : order.length = q + 4 := by
    rw [perm.length_eq, List.length_finRange, fam.dim]
  obtain ⟨e, tail⟩ := List.length_eq_one_iff.mp
    (show (order.drop (q + 3)).length = 1 by rw [List.length_drop, length]; omega)
  have split := List.take_append_drop (q + 3) order
  rw [tail] at split
  have omitted (i) (miss : i ∉ order.take (q + 3)) : i = e := by
    have hi : i ∈ order.take (q + 3) ++ [e] := by
      rw [split]
      exact perm.mem_iff.mpr (List.mem_finRange i)
    simpa [miss] using hi
  constructor
  · apply sufficient_iff_covers.mpr
    rintro i j ⟨_, _, _, _, tr, _⟩
    by_cases hi : i ∈ order.take (q + 3)
    · exact .inl hi
    by_cases hj : j ∈ order.take (q + 3)
    · exact .inr hj
    exact False.elim (tr.distinct ((omitted i hi).trans (omitted j hj).symm))
  · intro k works
    have := fam.expensive.2.1 _ works
    rw [List.length_take] at this
    omega

end BatchSharp.Family

/-- One concrete family, with no ordering restriction on the prefix
    result, and a three-batch plan attaining the unrestricted minimum. -/
theorem sharp_two_batches (q : Nat) (one : 1 ≤ q) :
    let c := BatchSharp.columns q
    (∀ i, 0 < c i) ∧ 5 < total c ∧
    AdaptiveMinimum c 5 (vote c 4 5) (q + 2) ∧
    TwoBatchMinimum c 5 (vote c 4 5) (q + 3) ∧
    Minimum c 5 (vote c 4 5) (q + 3) ∧
    (∃ Q, Q.length = q ∧ TwoFinalQuestions c 5 (vote c 4 5) Q) ∧
    (∀ n, CertificatesAtMost c 5 (vote c 4 5) n ↔ 2 ≤ n) ∧
    ∀ order : List (Fin (q + 4)), order.Perm (List.finRange _) →
      PrefixMinimum c 5 (vote c 4 5) order (q + 3) := by
  obtain ⟨A,b,C,E,G,fam⟩ := BatchSharp.layout q one
  obtain ⟨J,hj⟩ := fam.nonempty
  exact ⟨fam.pos, by rw [fam.capacity]; omega, fam.adaptive,
    fam.expensive.1, fam.expensive.2, ⟨_, fam.three_batches hj⟩,
    fam.certificate_max, fun _ => fam.prefix_minimum⟩

/-- With at most four columns, two batches match any Boolean decision
    tree on the fixed-total domain. This part needs no positivity. -/
theorem two_batches_small (few : m ≤ 4)
    (ha : AdaptiveMinimum c R f D) (hb : TwoBatchMinimum c R f B) : D = B := by
  apply Nat.le_antisymm (ha.2 _ (adaptive_of_two_batch hb.1))
  by_cases short : D ≤ 2
  · exact hb.2 D (depth_two ha.1 short)
  by_cases nonempty : 0 < m
  · let e : Fin m := ⟨0,nonempty⟩
    have le := hb.2 _ (two_batch_of_sufficient (BatchSharp.fixed_all_except c R f e))
    rw [List.length_erase_of_mem (List.mem_finRange e), List.length_finRange] at le
    omega
  · have full : Sufficient c R f (List.finRange m) :=
      fun _ _ _ _ same => congrArg f (funext fun i => same i (List.mem_finRange i))
    have le := hb.2 _ (two_batch_of_sufficient full)
    rw [List.length_finRange] at le
    omega

/-- The smallest universal loss is zero below five columns and one
    from five columns onward. -/
theorem best_two_batch_constant (m n : Nat) :
    (∀ c : Row m, (∀ i, 0 < c i) → ∀ R, 0 < R → R < total c →
      ∀ (u v : Int) (D B : Nat), AdaptiveMinimum c R (vote c u v) D →
        TwoBatchMinimum c R (vote c u v) B → B - D ≤ n) ↔
      m ≤ 4 ∨ 1 ≤ n := by
  constructor
  · intro all
    by_cases few : m ≤ 4
    · exact .inl few
    obtain ⟨q, one, dim⟩ : ∃ q, 1 ≤ q ∧ m = q + 4 :=
      ⟨m - 4, by omega, by omega⟩
    subst m
    obtain ⟨pos, total, ha, hb, _⟩ := sharp_two_batches q one
    have := all _ pos 5 (by decide) total 4 5 _ _ ha hb
    exact .inr (by omega)
  · intro bound c pos R _ _ u v D B ha hb
    rcases bound with few | large
    · have := two_batches_small few ha hb
      omega
    · have := two_batch_gap pos ha hb
      omega

#print axioms BatchSharp.Family.adaptive
#print axioms BatchSharp.Family.prefix_minimum
#print axioms sharp_two_batches
#print axioms two_batches_small
#print axioms best_two_batch_constant

end Transfers
