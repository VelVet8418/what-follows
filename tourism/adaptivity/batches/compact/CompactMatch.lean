import CompactCosts
import CompactLayout

/-!
# All five exact costs in every dimension at least h+k+1

Exchanging rows preserves the optimum for each fixed prefix order.
The proofs of the five costs use direct certificates and transfers.
-/

namespace Transfers

variable {m : Nat} {c : Row m} {R S h k n : Nat} {u v : Int}
  {order : List (Fin m)}

private theorem exchange_sufficient (balance : R + S = total c)
    (works : Sufficient c R (voteN c h k u v) order) :
    Sufficient c S (voteN c k h v u) order := by
  have comp (x : Row m) (hx : Feasible c S x) : Feasible c R (other c x) := by
    have input := other_feasible hx
    rw [show total c - S = R by omega] at input
    exact input
  have output (x : Row m) (hx : Feasible c S x) :
      voteN c h k u v (other c x) = voteN c k h v u x := by
    rw [Bool.eq_iff_iff, voteN_true, voteN_true, PassN, PassN, other_other hx]
    exact and_comm
  intro x y hx hy same
  have agree : Agree order (other c x) (other c y) :=
    fun t ht => congrArg (c t - ·) (same t ht)
  exact (output x hx).symm.trans ((works _ _ (comp x hx) (comp y hy) agree).trans (output y hy))

theorem reverse_prefix_minimum (balance : R + S = total c)
    (ok : PrefixMinimum c R (voteN c h k u v) order n) :
    PrefixMinimum c S (voteN c k h v u) order n :=
  ⟨exchange_sufficient balance ok.1,
    fun d hd => ok.2 d (exchange_sufficient (by omega) hd)⟩

namespace Compact

/-- The capacities, row total and both strict caps are explicit. -/
theorem ordered_measures (m a p M : Nat) (two : 2 ≤ a) (ap : a ≤ p) (floor : 4 ≤ M)
    (size : a + p + 1 ≤ m) :
    let c := columns m a p M
    let R := totalX a (M + p - 1)
    let f := decision c a p (M + p - 1) (middle m a p)
    (∀ i, 0 < c i) ∧ 0 < R ∧ R < total c ∧
    Minimum c R f (a + p) ∧ AdaptiveMinimum c R f a ∧ TwoBatchMinimum c R f a ∧
    (∀ n, CertificatesAtMost c R f n ↔ a ≤ n) ∧
    ∀ order : List (Fin m), order.Perm (List.finRange m) →
      order.Pairwise (fun i j => c j ≤ c i) → PrefixMinimum c R f order (a + p) := by
  obtain ⟨A, B, L, fam⟩ := layout_middle m a p M two ap floor size
  exact ⟨fam.pos, fam.nontrivial.1, fam.nontrivial.2, fam.fixed, fam.adaptive,
    fam.two_batch_minimum, fam.certificate_max, fun _ => fam.prefix_minimum⟩

end Compact

open Compact

/-- All ranks in either order, all intermediate floors M ≥ 4, and any
    positive number of trailing unit columns. -/
theorem compact_matching (m h k M : Nat) (hx : 2 ≤ h) (hy : 2 ≤ k) (floor : 4 ≤ M)
    (size : h + k + 1 ≤ m) :
    let c := columns m (min h k) (max h k) M
    ∃ (R : Nat) (u v : Int),
      (∀ i, 0 < c i) ∧ 0 < R ∧ R < total c ∧
      Minimum c R (voteN c h k u v) (h + k) ∧
      AdaptiveMinimum c R (voteN c h k u v) (min h k) ∧
      TwoBatchMinimum c R (voteN c h k u v) (min h k) ∧
      (∀ n, CertificatesAtMost c R (voteN c h k u v) n ↔ min h k ≤ n) ∧
      ∀ order : List (Fin m), order.Perm (List.finRange m) →
        order.Pairwise (fun i j => c j ≤ c i) →
        PrefixMinimum c R (voteN c h k u v) order (h + k) := by
  dsimp only
  by_cases hk : h ≤ k
  · rw [Nat.min_eq_left hk, Nat.max_eq_right hk]
    exact ⟨totalX h (M + k - 1), capX h (M + k - 1),
      capY (columns m h k M) (middle m h k), ordered_measures m h k M hx hk floor size⟩
  · have kh : k ≤ h := by omega
    rw [Nat.min_eq_right kh, Nat.max_eq_left kh, Nat.add_comm h k]
    obtain ⟨pos, lo, hi, fixed, adaptive, two, cert, pre⟩ :=
      ordered_measures m k h M hy kh floor (by omega)
    let c := columns m k h M
    let u := capX k (M + h - 1)
    let v := capY c (middle m k h)
    have bound := Nat.le_of_lt hi
    have balance := Nat.add_sub_of_le bound
    obtain ⟨hf, ha⟩ := reverse_minima (u := u) (v := v) bound fixed adaptive
    have hb := reverse_two_batch_minimum (u := u) (v := v) balance two
    refine ⟨total c - totalX k (M + h - 1), v, u, pos, ?_, ?_, hf, ha, hb, ?_, ?_⟩
    · unfold c
      omega
    · unfold c
      omega
    · intro n
      exact (reverse_certificates (h := k) (k := h) balance).symm.trans (cert n)
    · intro order perm sorted
      exact reverse_prefix_minimum balance (pre order perm sorted)

#print axioms reverse_prefix_minimum
#print axioms Compact.ordered_measures
#print axioms compact_matching

end Transfers
