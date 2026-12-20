import TwoBatch
import RankCertificates

/-!
# Two batches in the matching family for arbitrary ranks

The distinguished column selects the entire second list. In this
family, two batches attain the unrestricted depth for either naming
of the two rows.
-/

namespace Transfers

variable {m : Nat}

namespace Match

variable {a p q : Nat} {c x y : Row m} {o : Fin m} {H B U : List (Fin m)}

private theorem same_high (same : Agree H x y) : High x a H ↔ High y a H := by
  constructor
  · rintro ⟨S, nd, len, sub, full⟩
    exact ⟨S, nd, len, sub, fun t ht => (same t (sub ht)).symm.trans (full t ht)⟩
  · rintro ⟨S, nd, len, sub, full⟩
    exact ⟨S, nd, len, sub, fun t ht => (same t (sub ht)).trans (full t ht)⟩

private theorem same_chosen (same : Agree B x y) : Chosen x a B ↔ Chosen y a B := by
  constructor
  · rintro ⟨S, nd, len, sub, full⟩
    exact ⟨S, nd, len, sub, fun t ht => (same t (sub ht)).symm.trans (full t ht)⟩
  · rintro ⟨S, nd, len, sub, full⟩
    exact ⟨S, nd, len, sub, fun t ht => (same t (sub ht)).trans (full t ht)⟩

/-- A zero at o calls for the high block. Otherwise the candidate block
    suffices, including when the decision is already known. -/
theorem two_batch_example (fam : Family c a p q o H B U) :
    TwoBatchMinimum c (totalX a) (decision c a p) (1 + q) := by
  refine ⟨two_batch_iff.mpr ⟨[o], ?_⟩,
    fun d ok => (adaptive_example fam).2 d (adaptive_of_two_batch ok)⟩
  intro x _
  by_cases zero : x o = 0
  · refine ⟨H, ?_, ?_⟩
    · rw [List.length_singleton, fam.lh]
      exact Nat.add_le_add_left fam.pq 1
    intro y z hy hz ay az same
    have zero' : 0 ≠ 2 * a := by have := fam.two; omega
    rw [Bool.eq_iff_iff, classify fam hy, classify fam hz,
      ay o List.mem_cons_self, az o List.mem_cons_self, zero]
    simp [zero', same_high same]
  · refine ⟨B, by simp [fam.lb], ?_⟩
    intro y z hy hz ay az same
    rw [Bool.eq_iff_iff, classify fam hy, classify fam hz,
      ay o List.mem_cons_self, az o List.mem_cons_self]
    simp [zero, same_chosen same]

end Match

variable {c : Row m} {R S h k n : Nat} {u v : Int}

private theorem exchange_two_batch (balance : R + S = total c)
    (ok : TwoBatchAtMost c R (voteN c h k u v) n) :
    TwoBatchAtMost c S (voteN c k h v u) n := by
  have comp (x : Row m) (hx : Feasible c S x) : Feasible c R (other c x) := by
    have input := other_feasible hx
    rw [show total c - S = R by omega] at input
    exact input
  have output (x : Row m) (hx : Feasible c S x) :
      voteN c h k u v (other c x) = voteN c k h v u x := by
    rw [Bool.eq_iff_iff, voteN_true, voteN_true, PassN, PassN, other_other hx]
    exact and_comm
  have same {Q : List (Fin m)} {x y : Row m} (a : Agree Q x y) :
      Agree Q (other c x) (other c y) := fun t ht => congrArg (c t - ·) (a t ht)
  obtain ⟨q, second⟩ := two_batch_iff.mp ok
  apply two_batch_iff.mpr
  refine ⟨q, ?_⟩
  intro x hx
  obtain ⟨s, len, works⟩ := second _ (comp x hx)
  refine ⟨s, len, ?_⟩
  intro y z hy hz ay az eq
  have out := works _ _ (comp y hy) (comp z hz) (same ay) (same az) (same eq)
  rw [output y hy, output z hz] at out
  exact out

theorem reverse_two_batch (balance : R + S = total c) :
    TwoBatchAtMost c R (voteN c h k u v) n ↔ TwoBatchAtMost c S (voteN c k h v u) n :=
  ⟨exchange_two_batch balance, exchange_two_batch (by omega)⟩

theorem reverse_two_batch_minimum (balance : R + S = total c)
    (ok : TwoBatchMinimum c R (voteN c h k u v) n) :
    TwoBatchMinimum c S (voteN c k h v u) n :=
  ⟨exchange_two_batch balance ok.1,
    fun d hd => ok.2 d (exchange_two_batch (by omega) hd)⟩

open Match

/-- The same table realizes all bounds simultaneously. -/
theorem matching_two_batches (h k q : Nat) (hx : 2 ≤ h) (hy : 2 ≤ k) (hq : max h k ≤ q) :
    let p := max h k
    ∃ (c : Row (1 + p + q + p)) (R : Nat) (u v : Int),
      (∀ t, 0 < c t) ∧ 0 < R ∧ R < total c ∧
      Minimum c R (voteN c h k u v) (1 + p + q) ∧
      AdaptiveMinimum c R (voteN c h k u v) (1 + q) ∧
      TwoBatchMinimum c R (voteN c h k u v) (1 + q) ∧
      (∀ n, CertificatesAtMost c R (voteN c h k u v) n ↔ min h k ≤ n) ∧
      ∀ order : List (Fin (1 + p + q + p)), order.Perm (List.finRange _) →
        order.Pairwise (fun i j => c j ≤ c i) →
        PrefixMinimum c R (voteN c h k u v) order (1 + p + q) := by
  dsimp only
  by_cases hk : h ≤ k
  · rw [Nat.max_eq_right hk] at hq ⊢
    rw [Nat.min_eq_left hk]
    obtain ⟨o, H, B, U, fam⟩ := matching_layout h k q hx hk hq
    exact ⟨_, _, capX h, capY h k, fam.pos, fam.nontrivial.1, fam.nontrivial.2,
      fixed_example fam, adaptive_example fam, two_batch_example fam, certificate_max fam,
      fun _ => prefix_example fam⟩
  · have kh : k ≤ h := by omega
    rw [Nat.max_eq_left kh] at hq ⊢
    rw [Nat.min_eq_right kh]
    obtain ⟨o, H, B, U, fam⟩ := matching_layout k h q hy kh hq
    obtain ⟨lo, hi⟩ := fam.nontrivial
    let c := matching_capacity k h q
    have bound := Nat.le_of_lt hi
    obtain ⟨hf, ha⟩ := reverse_minima (u := capX k) (v := capY k h) bound
      (fixed_example fam) (adaptive_example fam)
    have hb := reverse_two_batch_minimum (u := capX k) (v := capY k h)
      (Nat.add_sub_of_le bound) (two_batch_example fam)
    refine ⟨c, total c - totalX k, capY k h, capX k, fam.pos, ?_, ?_, hf, ha, hb, ?_, ?_⟩
    · unfold c
      omega
    · unfold c
      omega
    · intro n
      exact (reverse_certificates (h := k) (k := h) (Nat.add_sub_of_le bound)).symm.trans
        (certificate_max fam n)
    · intro order perm sorted
      have works := prefix_sufficient_of_order fam.pos hx hy perm sorted ha.1
      rw [show 1 + q + max h k = 1 + h + q by omega] at works
      refine ⟨works, ?_⟩
      intro n ok
      have le := hf.1 _ ok
      rw [List.length_take] at le
      omega

#print axioms Match.two_batch_example
#print axioms reverse_two_batch
#print axioms reverse_two_batch_minimum
#print axioms matching_two_batches

end Transfers
