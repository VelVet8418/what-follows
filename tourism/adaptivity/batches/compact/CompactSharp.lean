import CompactMatch

/-!
# Sharpness of the rank bound and an explicit five-column example
-/

namespace Transfers

open Compact

/-- The uniform bound is exact at each dimension in this range. -/
theorem compact_rank_constant (m h k n : Nat) (hx : 2 ≤ h) (hy : 2 ≤ k)
    (size : h + k + 1 ≤ m) :
    (∀ c : Row m, (∀ i, 0 < c i) → ∀ R : Nat, 0 < R → R < total c →
      ∀ (u v : Int) (F D : Nat), Minimum c R (voteN c h k u v) F →
        AdaptiveMinimum c R (voteN c h k u v) D → F - D ≤ n) ↔
    max h k ≤ n := by
  constructor
  · intro all
    obtain ⟨R, u, v, pos, lo, hi, hf, ha, _⟩ := compact_matching m h k 4 hx hy (by decide) size
    have := all _ pos R lo hi u v _ _ hf ha
    omega
  · intro bound c pos R _ _ u v F D hf ha
    exact Nat.le_trans (rank_gap pos hx hy hf ha).2 bound

/-- The decision after asking column 0, with indices starting at zero. -/
theorem compact_five_decision (x : Row 5) (hx : Feasible (columns 5 2 2 4) 10 x) :
    vote (columns 5 2 2 4) 9 7 x = true ↔
      x 0 = 9 ∨ (x 0 = 8 ∧ x 3 = 2) ∨ (x 0 = 5 ∧ x 1 = 5) ∨ (x 0 = 6 ∧ x 2 = 4) := by
  rw [← voteN_two]
  change decision (columns 5 2 2 4) 2 2 5 [1, 2] x = true ↔ _
  rw [family5.classify hx]
  have le : x 0 ≤ 9 := hx.1 0
  simp [Test, residual, other, show columns 5 2 2 4 0 = 9 from rfl,
    show columns 5 2 2 4 1 = 5 from rfl, show columns 5 2 2 4 2 = 4 from rfl]
  omega

/-- The same five-column instance realizes all five minima. -/
theorem compact_five :
    let c := columns 5 2 2 4
    (List.finRange 5).map c = [9, 5, 4, 2, 1] ∧ total c = 21 ∧
    Minimum c 10 (vote c 9 7) 4 ∧ AdaptiveMinimum c 10 (vote c 9 7) 2 ∧
    TwoBatchMinimum c 10 (vote c 9 7) 2 ∧
    (∀ n, CertificatesAtMost c 10 (vote c 9 7) n ↔ 2 ≤ n) ∧
    ∀ order : List (Fin 5), order.Perm (List.finRange 5) →
      order.Pairwise (fun i j => c j ≤ c i) → PrefixMinimum c 10 (vote c 9 7) order 4 := by
  dsimp only
  rw [← voteN_two]
  exact ⟨parameters5.1, rfl, family5.fixed, family5.adaptive, family5.two_batch_minimum,
    family5.certificate_max, fun _ => family5.prefix_minimum⟩

#print axioms compact_rank_constant
#print axioms compact_five_decision
#print axioms compact_five

end Transfers
