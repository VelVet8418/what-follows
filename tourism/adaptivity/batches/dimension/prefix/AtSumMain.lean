import DimMain
import AtSumCosts

/-!
# Full prefix saving at m = h + k

The capacity prefix can cost max h k more than a decision tree at the
dimension where the unrestricted fixed-list bound already improves.
-/

namespace Transfers

namespace AtSum

/-- Explicit construction with the smaller rank first. -/
theorem ordered_measures (m a p : Nat) (two : 2 ≤ a) (ap : a ≤ p) (size : m = a + p) :
    let c := columns m p
    let R := amount a
    let f := decision c a p
    (∀ i, 0 < c i) ∧ 0 < R ∧ R < total c ∧
    Minimum c R f (a - 1) ∧ AdaptiveMinimum c R f (a - 1) ∧
    TwoBatchMinimum c R f (a - 1) ∧
    (∀ n, CertificatesAtMost c R f n ↔ a - 1 ≤ n) ∧
    ∀ order : List (Fin m), order.Perm (List.finRange m) →
      order.Pairwise (fun i j => c j ≤ c i) → PrefixMinimum c R f order (a + p - 1) := by
  obtain ⟨Y, O, j, fam⟩ := layout m a p two ap size
  exact ⟨fam.pos, fam.nontrivial.1, fam.nontrivial.2, fam.fixed, fam.adaptive,
    fam.two_batch, fam.certificate_max, fun _ => fam.prefix_minimum⟩

end AtSum

open AtSum

/-- Exact costs in both rank orders. All tie orders work for the same instance. -/
theorem prefix_at_sum (m h k : Nat) (hx : 2 ≤ h) (hy : 2 ≤ k) (size : m = h + k) :
    let c := columns m (max h k)
    let d := min h k - 1
    ∃ (R : Nat) (u v : Int),
      (∀ i, 0 < c i) ∧ 0 < R ∧ R < total c ∧
      Minimum c R (voteN c h k u v) d ∧
      AdaptiveMinimum c R (voteN c h k u v) d ∧
      TwoBatchMinimum c R (voteN c h k u v) d ∧
      (∀ n, CertificatesAtMost c R (voteN c h k u v) n ↔ d ≤ n) ∧
      ∀ order : List (Fin m), order.Perm (List.finRange m) →
        order.Pairwise (fun i j => c j ≤ c i) →
        PrefixMinimum c R (voteN c h k u v) order (d + max h k) := by
  dsimp only
  by_cases hk : h ≤ k
  · rw [Nat.min_eq_left hk, Nat.max_eq_right hk, show h - 1 + k = h + k - 1 by omega]
    exact ⟨amount h, capX h, capY k, ordered_measures m h k hx hk size⟩
  have kh : k ≤ h := by omega
  rw [Nat.min_eq_right kh, Nat.max_eq_left kh, show k - 1 + h = k + h - 1 by omega]
  obtain ⟨pos, lo, hi, fixed, adaptive, two, cert, pre⟩ :=
    ordered_measures m k h hy kh (by omega)
  have bound := Nat.le_of_lt hi
  have balance := Nat.add_sub_of_le bound
  obtain ⟨hf, ha⟩ := reverse_minima (u := capX k) (v := capY h) bound fixed adaptive
  have hb := reverse_two_batch_minimum (u := capX k) (v := capY h) balance two
  refine ⟨total (columns m h) - amount k, capY h, capX k, pos, by omega, by omega,
    hf, ha, hb, ?_, ?_⟩
  · intro n
    exact (reverse_certificates (h := k) (k := h) balance).symm.trans (cert n)
  intro order perm sorted
  exact reverse_prefix_minimum balance (pre order perm sorted)

/-- At this dimension the full saving is impossible for fixed lists,
yet attained by every sorted prefix order on one and the same instance. -/
theorem prefix_fixed_separation (m h k : Nat) (hx : 2 ≤ h) (hy : 2 ≤ k) (size : m = h + k) :
    (¬ ∃ (c : Row m) (R : Nat) (u v : Int) (F D : Nat),
      (∀ i, 0 < c i) ∧ 0 < R ∧ R < total c ∧
      Minimum c R (voteN c h k u v) F ∧
      AdaptiveMinimum c R (voteN c h k u v) D ∧ F - D = max h k) ∧
    (∃ (c : Row m) (R : Nat) (u v : Int) (D : Nat),
      (∀ i, 0 < c i) ∧ 0 < R ∧ R < total c ∧ D < min h k ∧
      Minimum c R (voteN c h k u v) D ∧
      AdaptiveMinimum c R (voteN c h k u v) D ∧
      ∀ order : List (Fin m), order.Perm (List.finRange m) →
        order.Pairwise (fun i j => c j ≤ c i) →
        PrefixMinimum c R (voteN c h k u v) order (D + max h k)) := by
  constructor
  · rw [full_saving_iff m h k hx hy]
    omega
  obtain ⟨R, u, v, pos, lo, hi, hf, ha, _, _, pre⟩ := prefix_at_sum m h k hx hy size
  exact ⟨_, R, u, v, min h k - 1, pos, lo, hi, by omega, hf, ha, pre⟩

#print axioms AtSum.Family.second
#print axioms AtSum.Family.classify
#print axioms AtSum.ordered_measures
#print axioms prefix_at_sum
#print axioms prefix_fixed_separation

end Transfers
