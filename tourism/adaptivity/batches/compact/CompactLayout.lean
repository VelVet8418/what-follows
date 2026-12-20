import CompactBase

/-!
# Column positions for the compact family

The intermediate block starts at index a-1 and runs from capacity
M+p-1 down to M. Its explicit list determines the second strict cap.
-/

namespace Transfers.Compact

def columns (m a p M : Nat) : Row m := fun i =>
  if i.val < a - 1 then N (M + p - 1)
  else if i.val < a - 1 + p then M + p - 1 - (i.val - (a - 1))
  else if i.val = a - 1 + p then 2
  else 1

def middle (m a p : Nat) : List (Fin m) :=
  ((List.finRange m).drop (a - 1)).take p

theorem layout_middle (m a p M : Nat) (two : 2 ≤ a) (ap : a ≤ p) (floor : 4 ≤ M)
    (size : a + p + 1 ≤ m) :
    ∃ A B L, Family (columns m a p M) a p (M + p - 1) A (middle m a p) B L := by
  let A := (List.finRange m).take (a - 1)
  have h : a - 1 + p < (List.finRange m).length := by rw [List.length_finRange]; omega
  let B := (List.finRange m)[a - 1 + p]
  let L := (List.finRange m).drop (a - 1 + p + 1)
  have lw : (middle m a p).length = p := by
    rw [middle, List.length_take, List.length_drop, List.length_finRange]
    omega
  have mid (i) (hi : i ∈ middle m a p) :
      a - 1 ≤ i.val ∧ i.val < a - 1 + p ∧ columns m a p M i + (i.val - (a - 1)) = M + p - 1 := by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hi
    have val : ((middle m a p)[k]).val = a - 1 + k := by
      simp only [middle, List.getElem_take, List.getElem_drop, List.getElem_finRange, Fin.val_cast]
    rw [lw] at hk
    simp only [columns, val]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    omega
  refine ⟨A, B, L, two, ap, ?_, lw, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [A, List.length_take, List.length_finRange]
    omega
  · rw [Ne, List.eq_nil_iff_length_eq_zero]
    simp only [L, List.length_drop, List.length_finRange]
    omega
  · apply List.Perm.of_eq
    unfold A middle B L
    rw [List.append_assoc, ← List.drop_eq_getElem_cons h, ← List.drop_drop,
      List.take_append_drop, List.take_append_drop]
  · intro i hi
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hi
    have lt : k < a - 1 := by simp only [A, List.length_take] at hk; omega
    simp [columns, A, List.getElem_finRange, lt]
  · intro i hi
    have := mid i hi
    omega
  · intro i hi j hj eq
    have mi := mid i hi
    have mj := mid j hj
    apply Fin.ext
    omega
  · simp [columns, B, List.getElem_finRange, show ¬ a - 1 + p < a - 1 by omega]
  · intro i hi
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hi
    simp only [columns, L, List.getElem_drop, List.getElem_finRange, Fin.val_cast]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem layout (m a p M : Nat) (two : 2 ≤ a) (ap : a ≤ p) (floor : 4 ≤ M)
    (size : a + p + 1 ≤ m) :
    ∃ A W B L, Family (columns m a p M) a p (M + p - 1) A W B L := by
  obtain ⟨A, B, L, f⟩ := layout_middle m a p M two ap floor size
  exact ⟨A, middle m a p, B, L, f⟩

theorem family5 :
    Family (columns 5 2 2 4) 2 2 5 [0] [1, 2] 3 [4] := by
  refine ⟨by decide, by decide, rfl, rfl, by decide, List.Perm.of_eq rfl,
    by decide, by decide, by decide, rfl, by decide⟩

theorem parameters5 :
    (List.finRange 5).map (columns 5 2 2 4) = [9, 5, 4, 2, 1] ∧
    totalX 2 5 = 10 ∧ capX 2 5 = 9 ∧ capY (columns 5 2 2 4) [1, 2] = 7 :=
  ⟨rfl, rfl, rfl, rfl⟩

#print axioms layout_middle
#print axioms layout
#print axioms family5
#print axioms parameters5

end Transfers.Compact
