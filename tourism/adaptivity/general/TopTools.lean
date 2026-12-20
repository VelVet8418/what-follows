import Top
import ScheduleTools

/-!
# A cap for the largest h entries

At a threshold s, a list of h cells contributes at most h*s plus
the total excess above s. A list containing every cell above s and
no cell below s attains this upper bound, even when there are ties.
-/

namespace Transfers

variable {m : Nat}

/-- Reorder the underlying positions to realize a prescribed permutation
of their values. Equal values may have many different source positions. -/
theorem reorder_values {r : Row m} {U : List (Fin m)} {values : List Nat}
    (perm : (U.map r).Perm values) :
    ∃ V : List (Fin m), V.Perm U ∧ V.map r = values := by
  induction values generalizing U with
  | nil =>
    have e := perm.length_eq
    simp only [List.length_map, List.length_nil, List.length_eq_zero_iff] at e
    exact ⟨[], e ▸ List.Perm.refl [], rfl⟩
  | cons b values ih =>
    obtain ⟨k, hk, rk⟩ := List.mem_map.mp (perm.mem_iff.mpr List.mem_cons_self)
    have head := List.perm_cons_erase hk
    have rest := (head.map r).symm.trans perm
    rw [List.map_cons, rk] at rest
    obtain ⟨V, pv, ev⟩ := ih ((List.perm_cons b).mp rest)
    exact ⟨k :: V, (pv.cons k).trans head.symm, by rw [List.map_cons, rk, ev]⟩

/-- Split a permuted reply list into two blocks of matching positions. -/
theorem split_values {r : Row m} {U : List (Fin m)} {L M : List Nat}
    (perm : (U.map r).Perm (L ++ M)) :
    ∃ P Q : List (Fin m), (P ++ Q).Perm U ∧ P.map r = L ∧ Q.map r = M := by
  obtain ⟨V, pv, ev⟩ := reorder_values perm
  refine ⟨V.take L.length, V.drop L.length, ?_, ?_, ?_⟩
  · rw [List.take_append_drop]
    exact pv
  · rw [List.map_take, ev, List.take_left]
  · rw [List.map_drop, ev, List.drop_left]


private theorem perm_of_subset {L K : List (Fin m)} (nd : L.Nodup)
    (sub : L ⊆ K) (len : L.length = K.length) : L.Perm K := by
  induction L generalizing K with
  | nil =>
    have e := List.length_eq_zero_iff.mp len.symm
    rw [e]
  | cons a L ih =>
    have ha := sub List.mem_cons_self
    obtain ⟨miss, nd'⟩ := List.nodup_cons.mp nd
    have rest : L ⊆ K.erase a := by
      intro k hk
      have ka : k ≠ a := fun e => miss (e ▸ hk)
      exact (List.mem_erase_of_ne ka).mpr (sub (List.mem_cons_of_mem a hk))
    have len' : L.length = (K.erase a).length := by
      rw [List.length_erase_of_mem ha, ← len, List.length_cons, Nat.add_sub_cancel]
    exact ((ih nd' rest len').cons a).trans (List.perm_cons_erase ha).symm

/-- Excluding a list V removes at most its length from E. In the equality
case every exclusion is effective, so V has no repetitions and lies in E. -/
theorem avoid_columns {E : List (Fin m)} (nd : E.Nodup) (V : List (Fin m)) :
    ∃ W : List (Fin m), W.Nodup ∧ (∀ k, k ∈ W ↔ k ∈ E ∧ k ∉ V) ∧
      E.length ≤ W.length + V.length ∧
      (E.length = W.length + V.length → V.Nodup ∧ V ⊆ E) := by
  let f := fun k : Fin m => decide (k ∈ V)
  let T := E.filter f
  let W := E.filter (fun k => !f k)
  have nt : T.Nodup := List.filter_sublist.nodup nd
  have tv : T ⊆ V := by
    intro k hk
    exact of_decide_eq_true (List.mem_filter.mp hk).2
  have eq : T.length + W.length = E.length := by
    simpa only [List.length_append] using (List.filter_append_perm f E).length_eq
  have := nt.length_le_of_subset tv
  refine ⟨W, List.filter_sublist.nodup nd, fun k => by simp [W, f], by omega, ?_⟩
  intro tight
  have perm := perm_of_subset nt tv (by omega)
  exact ⟨nt.perm perm, fun _ hk => (List.mem_filter.mp (perm.mem_iff.mpr hk)).1⟩

private theorem threshold (x : Row m) (s : Nat) (L : List (Fin m)) :
    (L.map x).sum ≤ L.length * s + (L.map fun k => x k - s).sum ∧
    ((∀ k ∈ L, s ≤ x k) →
      (L.map x).sum = L.length * s + (L.map fun k => x k - s).sum) := by
  induction L with
  | nil => simp
  | cons k L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    constructor
    · omega
    · intro high
      have := high k List.mem_cons_self
      have := ih.2 (fun t ht => high t (List.mem_cons_of_mem k ht))
      omega

/-- The selected entries maximize the sum among all lists of the same
length with no repeated index. -/
theorem top_sum_le {x : Row m} {s : Nat} {A W : List (Fin m)}
    (nd : A.Nodup) (low : ∀ k ∈ A, s ≤ x k) (small : ∀ k, k ∉ A → x k ≤ s)
    (wd : W.Nodup) (len : W.length = A.length) :
    (W.map x).sum ≤ (A.map x).sum := by
  let excess : Row m := fun k => x k - s
  have full : total excess = (A.map excess).sum := by
    rw [total_eq_partial_add nd]
    have outside : ∀ k ∈ (List.finRange m).filter (fun k => !decide (k ∈ A)),
        excess k = 0 := by
      intro k hk
      exact Nat.sub_eq_zero_of_le (small k (by simpa using hk))
    rw [List.map_congr_left (g := fun _ => 0) outside]
    simp [List.map_const', List.sum_replicate_nat]
  have part : (W.map excess).sum ≤ total excess := by
    rw [total_eq_partial_add wd]
    exact Nat.le_add_right ..
  have eq := (threshold x s A).2 low
  have le := (threshold x s W).1
  rw [len] at le
  rw [full] at part
  unfold excess at part
  omega

/-- A cap on a maximizing set bounds every witness of the same size. -/
theorem below_top {x : Row m} {u : Int} {s h : Nat} {A : List (Fin m)}
    (nd : A.Nodup) (len : A.length = h) (cap : (↑(A.map x).sum : Int) ≤ u)
    (low : ∀ k ∈ A, s ≤ x k) (small : ∀ k, k ∉ A → x k ≤ s) : ¬ AboveN x h u := by
  rintro ⟨W, wd, wl, pass⟩
  have := top_sum_le nd low small wd (wl.trans len.symm)
  omega

#print axioms split_values
#print axioms avoid_columns
#print axioms top_sum_le
#print axioms below_top

end Transfers
