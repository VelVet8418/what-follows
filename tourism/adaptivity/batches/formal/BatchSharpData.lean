import BatchBound

/-!
# The sharp family for the cost of two batches

There are q+4 columns. Their capacities are 4,3,3, then q copies of
2 and a single 1. The first-row sum is five and the strict caps are
four and five.
-/

namespace Transfers.BatchSharp

variable {m : Nat}

structure Family (c : Row m) (q : Nat) (A B C E : Fin m) (G : List (Fin m)) : Prop where
  one : 1 ≤ q
  len : G.length = q
  order : (A :: B :: C :: E :: G).Perm (List.finRange m)
  ca : c A = 4
  cb : c B = 3
  cc : c C = 3
  ce : c E = 1
  cg : ∀ i ∈ G, c i = 2

def columns (q : Nat) : Row (q + 4) := fun i =>
  if i.val = 0 then 4 else if i.val < 3 then 3 else if i.val = q + 3 then 1 else 2

def high (A B C i : Fin m) : Prop := i = A ∨ i = B ∨ i = C

theorem layout (q : Nat) (one : 1 ≤ q) :
    ∃ A B C E G, Family (columns q) q A B C E G := by
  let A : Fin (q + 4) := ⟨0, by omega⟩
  let B : Fin (q + 4) := ⟨1, by omega⟩
  let C : Fin (q + 4) := ⟨2, by omega⟩
  let E : Fin (q + 4) := ⟨q + 3, by omega⟩
  have nd : [A,B,C,E].Nodup := by simp [A, B, C, E, Fin.ext_iff]
  obtain ⟨G, gd, mem, _, _⟩ := avoid_columns (List.nodup_finRange _) [A,B,C,E]
  have apart (i) (hi : i ∈ G) : i ∉ [A,B,C,E] := ((mem i).mp hi).2
  have all : (A :: B :: C :: E :: G).Nodup := by
    change ([A,B,C,E] ++ G).Nodup
    exact List.nodup_append.mpr ⟨nd, gd, fun i hi j hj e => apart j hj (e ▸ hi)⟩
  have perm : (A :: B :: C :: E :: G).Perm (List.finRange _) := by
    rw [List.perm_ext_iff_of_nodup all (List.nodup_finRange _)]
    intro i
    change i ∈ [A,B,C,E] ++ G ↔ _
    rw [List.mem_append, mem]
    by_cases h : i ∈ [A,B,C,E] <;> simp [h]
  have len := perm.length_eq
  simp only [List.length_cons, List.length_finRange] at len
  refine ⟨A, B, C, E, G, one, by omega, perm, rfl, rfl, rfl, ?_, ?_⟩
  · simp [columns, E]
  · intro i hi
    have miss := apart i hi
    have ne0 : i.val ≠ 0 := fun e => miss (by simp [show i = A from Fin.ext e])
    have ne1 : i.val ≠ 1 := fun e => miss (by simp [show i = B from Fin.ext e])
    have ne2 : i.val ≠ 2 := fun e => miss (by simp [show i = C from Fin.ext e])
    have ne3 : i.val ≠ q + 3 := fun e => miss (by simp [show i = E from Fin.ext e])
    simp [columns, ne0, ne3, show ¬ i.val < 3 by omega]

variable {q : Nat} {c x y z : Row m} {A B C E i j k l r : Fin m} {G Q : List (Fin m)}

namespace Family

variable (f : Family c q A B C E G)
include f

theorem dim : m = q + 4 := by
  have eq := f.order.length_eq
  simp only [List.length_cons, f.len, List.length_finRange] at eq
  omega

theorem nd : (A :: B :: C :: E :: G).Nodup := f.order.symm.nodup (List.nodup_finRange m)

theorem gd : G.Nodup := (((f.nd.tail).tail).tail).tail

theorem nonempty : ∃ i, i ∈ G := by
  have h := f.one
  have ne : G ≠ [] := by intro e; have := f.len; simp [e] at this; omega
  exact List.exists_mem_of_ne_nil _ ne

theorem member (i) : high A B C i ∨ i = E ∨ i ∈ G := by
  have mem := f.order.mem_iff.mpr (List.mem_finRange i)
  simpa only [high, List.mem_cons, or_assoc] using mem

theorem cap_high (hi : high A B C i) : 3 ≤ c i := by
  rcases hi with rfl | rfl | rfl <;> simp [f.ca, f.cb, f.cc]

theorem pos (i) : 0 < c i := by
  rcases f.member i with hi | rfl | hg
  · exact Nat.lt_of_lt_of_le (by decide) (f.cap_high hi)
  · simp [f.ce]
  · simp [f.cg _ hg]

theorem ne (hi : high A B C i) (hj : j ∈ G) : i ≠ j := by
  intro eq
  have := f.cap_high hi
  rw [eq, f.cg _ hj] at this
  omega

theorem ab : A ≠ B := by intro eq; have := f.ca; rw [eq, f.cb] at this; omega
theorem ac : A ≠ C := by intro eq; have := f.ca; rw [eq, f.cc] at this; omega
theorem bc : B ≠ C := by
  exact fun eq => (List.nodup_cons.mp f.nd.tail).1 (by simp [eq])
theorem ae : A ≠ E := by intro eq; have := f.ca; rw [eq, f.ce] at this; omega
theorem be : B ≠ E := by intro eq; have := f.cb; rw [eq, f.ce] at this; omega
theorem ce_ne : C ≠ E := by intro eq; have := f.cc; rw [eq, f.ce] at this; omega
theorem ag (hi : i ∈ G) : A ≠ i := f.ne (.inl rfl) hi
theorem bg (hi : i ∈ G) : B ≠ i := f.ne (.inr (.inl rfl)) hi
theorem cg_ne (hi : i ∈ G) : C ≠ i := f.ne (.inr (.inr rfl)) hi
theorem eg (hi : i ∈ G) : E ≠ i := by
  intro eq
  have := f.ce
  rw [eq, f.cg _ hi] at this
  omega

theorem sum (x : Row m) :
    total x = x A + x B + x C + x E + (G.map x).sum := by
  rw [total, ← (f.order.map x).sum_nat]
  simp only [List.map_cons, List.sum_cons]
  omega

theorem capacity : total c = 11 + 2 * q := by
  rw [f.sum, f.ca, f.cb, f.cc, f.ce, List.map_congr_left (g := fun _ => 2) f.cg]
  simp [List.map_const', List.sum_replicate_nat, f.len, Nat.mul_comm]

theorem cap_non_a (ia : i ≠ A) : c i ≤ 3 := by
  rcases f.member i with (eq | eq | eq) | eq | hg
  · exact False.elim (ia eq)
  · simp [eq, f.cb]
  · simp [eq, f.cc]
  · simp [eq, f.ce]
  · simp [f.cg _ hg]

theorem cap_small (ia : i ≠ A) (ib : i ≠ B) (ic : i ≠ C) : c i ≤ 2 := by
  rcases f.member i with (eq | eq | eq) | eq | hg
  · exact False.elim (ia eq)
  · exact False.elim (ib eq)
  · exact False.elim (ic eq)
  · simp [eq, f.ce]
  · simp [f.cg _ hg]

end Family

#print axioms layout
#print axioms Family.capacity

end Transfers.BatchSharp
