import CompactFour

/-!
# The exact fixed-list saving for two peaks at every dimension

The full saving for arbitrary ranks is attainable only if m ≥ max(h,k)+3.
When one rank is two, the compact construction reaches this threshold.
-/

namespace Transfers

/-- A uniform bound for two peaks with no dimension restriction. -/
theorem best_two_peak_constant_all (m n : Nat) :
    (∀ c : Row m, (∀ i, 0 < c i) → ∀ R, 0 < R → R < total c →
      ∀ u v F D, Minimum c R (vote c u v) F →
        AdaptiveMinimum c R (vote c u v) D → F - D ≤ n) ↔
      min 2 (m - 3) ≤ n := by
  constructor
  · intro all
    by_cases large : 5 ≤ m
    · have exact_bound := compact_rank_constant m 2 2 n (by decide) (by decide) large
      simp only [voteN_two, Nat.max_self] at exact_bound
      have := exact_bound.mp all
      omega
    by_cases small : m ≤ 3
    · omega
    have : m = 4 := by omega
    subst m
    obtain ⟨_, pos, cap, hf, ha, _⟩ := compact_four
    have := all _ pos 2 (by decide) (by omega) 0 4 3 2 hf ha
    omega
  · intro bound c pos R _ _ u v F D hf ha
    have small := dimension_gap hf ha
    have full : F - D ≤ 2 := by
      rw [← voteN_two] at hf ha
      exact (rank_gap pos (by decide) (by decide) hf ha).2
    omega

/-- In particular, the five-column two-peak example has minimum size.
    This threshold holds for every pair of ranks with smaller rank two. -/
theorem compact_threshold (m h k : Nat) (two : min h k = 2) :
    (∃ (c : Row m) (R : Nat) (u v : Int) (F D : Nat),
      (∀ i, 0 < c i) ∧ 0 < R ∧ R < total c ∧
      Minimum c R (voteN c h k u v) F ∧ AdaptiveMinimum c R (voteN c h k u v) D ∧
      F - D = max h k) ↔ h + k + 1 ≤ m := by
  constructor
  · rintro ⟨_, _, _, _, _, _, _, _, _, hf, ha, eq⟩
    have := dimension_gap hf ha
    omega
  · intro size
    obtain ⟨R, u, v, pos, lo, hi, hf, ha, _⟩ :=
      compact_matching m h k 4 (by omega) (by omega) (by decide) size
    exact ⟨_, R, u, v, _, _, pos, lo, hi, hf, ha, by omega⟩

#print axioms best_two_peak_constant_all
#print axioms compact_threshold

end Transfers
