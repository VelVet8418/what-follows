import Adaptive

/-!
# Endpoints of the reply strategies

The scheduler reserves two unasked coordinates. The arithmetic construction
supplies opposite completions there. The optional third completion permits
one more question when every query stays in the variable set.
-/

namespace Transfers

variable {m : Nat}

def Fork (c : Row m) (R : Nat) (f : Row m → Bool) (V : List (Fin m))
    (bonus : Bool) (r : Row m) (u v : Fin m) : Prop :=
  ∃ x y, Feasible c R x ∧ Feasible c R y ∧ f x ≠ f y ∧
    (∀ k, k ≠ u → k ≠ v → x k = r k ∧ y k = r k) ∧
    (bonus = true → ∃ w, Feasible c R w ∧ f w ≠ f y ∧ Agree V w y)

/-- A nonempty list can end in a positive value whenever it has one. -/
theorem split_last (L : List Nat) (h : 0 < L.length) :
    ∃ P a, (P ++ [a]).Perm L ∧ (a = 0 → ∀ b ∈ L, b = 0) := by
  have pick : ∃ a ∈ L, a = 0 → ∀ b ∈ L, b = 0 := by
    by_cases pos : ∃ a ∈ L, a ≠ 0
    · obtain ⟨a, ha, hn⟩ := pos
      exact ⟨a, ha, fun e => False.elim (hn e)⟩
    · have hn : L ≠ [] := by intro e; subst L; simp at h
      exact ⟨_, List.getLast_mem hn, fun _ b hb =>
        Decidable.byContradiction fun ne => pos ⟨b, hb, ne⟩⟩
  obtain ⟨a, ha, hz⟩ := pick
  exact ⟨L.erase a, a, List.perm_append_comm.trans (List.perm_cons_erase ha).symm, hz⟩

/-- Split a finite row into an arbitrary duplicate-free list and its complement. -/
theorem total_eq_partial_add {B : List (Fin m)} (nd : B.Nodup) (x : Row m) :
    total x = (B.map x).sum +
      (((List.finRange m).filter (fun k => !decide (k ∈ B))).map x).sum := by
  have nd' : ((List.finRange m).filter (fun k => decide (k ∈ B))).Nodup :=
    List.filter_sublist.nodup (List.nodup_finRange m)
  have p : ((List.finRange m).filter (fun k => decide (k ∈ B))).Perm B := by
    rw [List.perm_ext_iff_of_nodup nd' nd]
    intro k
    simp
  have hp := ((List.filter_append_perm (fun k => decide (k ∈ B))
    (List.finRange m)).map x).sum_nat
  rw [List.map_append, List.sum_append, (p.map x).sum_nat] at hp
  exact hp.symm

theorem total_eq_of_partial_sum {x y : Row m} {B : List (Fin m)} (nd : B.Nodup)
    (off : ∀ k, k ∉ B → x k = y k) (p : (B.map x).sum = (B.map y).sum) :
    total x = total y := by
  rw [total_eq_partial_add nd x, total_eq_partial_add nd y, p]
  congr 2
  apply List.map_congr_left
  intro k hk
  exact off k (by simpa using hk)

theorem total_eq_of_partial_perm {x y : Row m} {B : List (Fin m)} (nd : B.Nodup)
    (off : ∀ k, k ∉ B → x k = y k) (p : (B.map x).Perm (B.map y)) :
    total x = total y :=
  total_eq_of_partial_sum nd off p.sum_nat

end Transfers
