import FixedExample
import MakeFamily
import RankBound
import Reverse

/-!
# Attaining the bound

The larger peak length is the sharp constant, separately at every
dimension of at least one plus three times that length.
-/

namespace Transfers
namespace Match

variable {m a p q : Nat} {c x y : Row m} {o : Fin m} {H B U : List (Fin m)}

private theorem agree_high (same : Agree H x y) : High x a H ↔ High y a H := by
  constructor
  · rintro ⟨S, nd, len, sub, full⟩
    exact ⟨S, nd, len, sub, fun t ht => (same t (sub ht)).symm.trans (full t ht)⟩
  · rintro ⟨S, nd, len, sub, full⟩
    exact ⟨S, nd, len, sub, fun t ht => (same t (sub ht)).trans (full t ht)⟩

private theorem agree_chosen (same : Agree B x y) : Chosen x a B ↔ Chosen y a B := by
  constructor
  · rintro ⟨S, nd, len, sub, full⟩
    exact ⟨S, nd, len, sub, fun t ht => (same t (sub ht)).symm.trans (full t ht)⟩
  · rintro ⟨S, nd, len, sub, full⟩
    exact ⟨S, nd, len, sub, fun t ht => (same t (sub ht)).trans (full t ht)⟩

/-- Ask o, then ask only the high block on zero or only the candidates
    on a full answer. All other answers terminate immediately. -/
theorem adaptive_upper (fam : Family c a p q o H B U) :
    AdaptiveAtMost c (totalX a) (decision c a p) (1 + q) := by
  classical
  let highTest (x : Row m) := decide (High x a H)
  let candTest (x : Row m) := decide (Chosen x a B)
  have highWorks : Sufficient c (totalX a) highTest H := by
    intro x y _ _ same
    rw [Bool.eq_iff_iff]
    simpa [highTest] using (agree_high (a := a) same)
  have candWorks : Sufficient c (totalX a) candTest B := by
    intro x y _ _ same
    rw [Bool.eq_iff_iff]
    simpa [candTest] using (agree_chosen (a := a) same)
  obtain ⟨high, htest, hdepth⟩ := adaptive_of_sufficient highWorks
  obtain ⟨chosen, ctest, cdepth⟩ := adaptive_of_sufficient candWorks
  let branch (b : Nat) : Tree m :=
    if b = 0 then high else if b = 2 * a then chosen else .leaf false
  have run (x : Row m) (hx : Feasible c (totalX a) x) :
      (branch (x o)).eval x = decision c a p x ∧
      ((branch (x o)).path x).length ≤ q := by
    have two := fam.two
    have ne : 2 * a ≠ 0 := by omega
    unfold branch
    split
    · next eq =>
      have length := hdepth x hx
      rw [fam.lh] at length
      refine ⟨?_, Nat.le_trans length fam.pq⟩
      rw [htest x hx, Bool.eq_iff_iff, classify fam hx]
      simp [highTest, eq, ne.symm]
    · next nz =>
      split
      · next eq =>
        have length := cdepth x hx
        rw [fam.lb] at length
        refine ⟨?_, length⟩
        rw [ctest x hx, Bool.eq_iff_iff, classify fam hx]
        simp [candTest, eq, ne]
      · next nf =>
        have no : decision c a p x ≠ true := by
          rw [Ne, classify fam hx]
          simp [nz, nf]
        exact ⟨(Bool.eq_false_iff.mpr no).symm, Nat.zero_le _⟩
  refine ⟨.ask o branch, fun x hx => (run x hx).1, ?_⟩
  intro x hx
  have := (run x hx).2
  rw [Tree.path, List.length_cons]
  omega

/-- The general upper bound on the saving supplies the matching adaptive
    lower bound once the fixed optimum has been established. -/
theorem adaptive_example (fam : Family c a p q o H B U) :
    AdaptiveMinimum c (totalX a) (decision c a p) (1 + q) := by
  obtain ⟨d, ha⟩ := adaptive_minimum_exists c (totalX a) (decision c a p)
  have gap := rank_gap fam.pos fam.two (Nat.le_trans fam.two fam.ap)
    (u := capX a) (v := capY a p) (fixed_example fam) ha
  have := fam.ap
  refine ⟨adaptive_upper fam, ?_⟩
  intro n ok
  have := ha.2 n ok
  omega

/-- The capacity vector is explicit. Its two row totals are positive. -/
theorem exact_family (a p q : Nat) (two : 2 ≤ a) (ap : a ≤ p) (pq : p ≤ q) :
    let c := matching_capacity a p q
    (∀ t, 0 < c t) ∧ 0 < totalX a ∧ totalX a < total c ∧
    Minimum c (totalX a) (decision c a p) (1 + p + q) ∧
    AdaptiveMinimum c (totalX a) (decision c a p) (1 + q) := by
  obtain ⟨o, H, B, U, fam⟩ := matching_layout a p q two ap pq
  exact ⟨fam.pos, fam.nontrivial.1, fam.nontrivial.2, fixed_example fam, adaptive_example fam⟩

end Match

open Match

/-- No ordering of h and k is required. Swap the two rows if needed. -/
theorem matching_ranks (h k q : Nat) (hx : 2 ≤ h) (hy : 2 ≤ k) (hq : max h k ≤ q) :
    let p := max h k
    ∃ (c : Row (1 + p + q + p)) (R : Nat) (u v : Int),
      (∀ t, 0 < c t) ∧ 0 < R ∧ R < total c ∧
      Minimum c R (voteN c h k u v) (1 + p + q) ∧
      AdaptiveMinimum c R (voteN c h k u v) (1 + q) := by
  dsimp only
  by_cases hk : h ≤ k
  · rw [Nat.max_eq_right hk] at hq ⊢
    exact ⟨matching_capacity h k q, totalX h, capX h, capY h k, exact_family h k q hx hk hq⟩
  · have kh : k ≤ h := by omega
    rw [Nat.max_eq_left kh] at hq ⊢
    obtain ⟨pos, lo, hi, hf, ha⟩ := exact_family k h q hy kh hq
    let c := matching_capacity k h q
    refine ⟨c, total c - totalX k, capY k h, capX k, pos, ?_, ?_, ?_⟩
    · unfold c
      omega
    · unfold c
      omega
    · exact reverse_minima (u := capX k) (v := capY k h) (Nat.le_of_lt hi) hf ha

/-- At each such dimension, a proposed nonnegative saving bound holds
    on every instance if and only if it is at least the larger rank. -/
theorem best_rank_constant (m h k n : Nat) (hx : 2 ≤ h) (hy : 2 ≤ k)
    (size : 1 + 3 * max h k ≤ m) :
    (∀ c : Row m, (∀ t, 0 < c t) → ∀ R : Nat, 0 < R → R < total c →
      ∀ (u v : Int) (F D : Nat), Minimum c R (voteN c h k u v) F →
        AdaptiveMinimum c R (voteN c h k u v) D → F - D ≤ n) ↔
    max h k ≤ n := by
  constructor
  · intro all
    obtain ⟨q, hq, dim⟩ : ∃ q, max h k ≤ q ∧ m = 1 + max h k + q + max h k :=
      ⟨m - (1 + 2 * max h k), by omega, by omega⟩
    subst m
    obtain ⟨c, R, u, v, pos, lo, hi, hf, ha⟩ := matching_ranks h k q hx hy hq
    have := all c pos R lo hi u v _ _ hf ha
    omega
  · intro bound c pos R _ _ u v F D hf ha
    exact Nat.le_trans (rank_gap pos hx hy hf ha).2 bound

#print axioms Match.adaptive_upper
#print axioms Match.adaptive_example
#print axioms Match.exact_family
#print axioms matching_ranks
#print axioms best_rank_constant

end Transfers
