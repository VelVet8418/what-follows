import CompactSharp

/-!
# A full prefix saving at the sum of the ranks

There are p columns of capacity five, a - 1 columns of capacity two,
and a final unit column. The row of rank a has one unit more than
the combined capacity of the middle block.
-/

namespace Transfers.AtSum

variable {m a p : Nat} {c : Row m} {O Y : List (Fin m)} {j w : Fin m}

def columns (m p : Nat) : Row m := fun i =>
  if i.val < p then 5 else if i.val + 1 < m then 2 else 1

def amount (a : Nat) : Nat := (a - 1) * 2 + 1
def capX (a : Nat) : Int := (↑(amount a) : Int) - 1
def capY (p : Nat) : Int := (↑(p * 5) : Int) - 2

noncomputable def decision (c : Row m) (a p : Nat) : Row m → Bool :=
  voteN c a p (capX a) (capY p)

structure Family (c : Row m) (a p : Nat) (Y O : List (Fin m)) (j : Fin m) : Prop where
  two : 2 ≤ a
  ap : a ≤ p
  ys : Y.length = p
  os : O.length = a - 1
  perm : (Y ++ O ++ [j]).Perm (List.finRange m)
  cy : ∀ w ∈ Y, c w = 5
  co : ∀ i ∈ O, c i = 2
  cj : c j = 1

theorem layout (m a p : Nat) (two : 2 ≤ a) (ap : a ≤ p) (size : m = a + p) :
    ∃ Y O j, Family (columns m p) a p Y O j := by
  let Y := (List.finRange m).take p
  let O := ((List.finRange m).drop p).take (a - 1)
  have lt : p + (a - 1) < (List.finRange m).length := by rw [List.length_finRange]; omega
  let j := (List.finRange m)[p + (a - 1)]
  refine ⟨Y,O,j,two,ap,?_,?_,?_,?_,?_,?_⟩
  · unfold Y
    rw [List.length_take,List.length_finRange]
    omega
  · unfold O
    rw [List.length_take,List.length_drop,List.length_finRange]
    omega
  · have nil : (List.finRange m).drop (p + (a - 1) + 1) = [] := by
      apply List.length_eq_zero_iff.mp
      rw [List.length_drop,List.length_finRange]
      omega
    apply List.Perm.of_eq
    unfold Y O j
    rw [List.append_assoc,← nil,← List.drop_eq_getElem_cons lt,← List.drop_drop,
      List.take_append_drop,List.take_append_drop]
  · intro w hw
    obtain ⟨t,ht,rfl⟩ := List.mem_iff_getElem.mp hw
    have tp : t < p := by simp only [Y,List.length_take] at ht; omega
    simp [columns,Y,List.getElem_finRange,tp]
  · intro i hi
    obtain ⟨t,ht,rfl⟩ := List.mem_iff_getElem.mp hi
    have ta : t < a - 1 := by simp only [O,List.length_take] at ht; omega
    simp only [columns,O,List.getElem_take,List.getElem_drop,List.getElem_finRange,Fin.val_cast]
    rw [ite_eq_right (by omega),ite_eq_left (by omega)]
  simp only [columns,j,List.getElem_finRange,Fin.val_cast]
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]

namespace Family

variable (f : Family c a p Y O j)
include f

theorem nd : (Y ++ O ++ [j]).Nodup := f.perm.nodup_iff.mpr (List.nodup_finRange m)
theorem both : (Y ++ O).Nodup := (List.nodup_append.mp f.nd).1
theorem ynd : Y.Nodup := (List.nodup_append.mp f.both).1
theorem ond : O.Nodup := (List.nodup_append.mp f.both).2.1

theorem dim : m = a + p := by
  have len := f.perm.length_eq
  rw [List.length_append,List.length_append,List.length_cons,List.length_nil,
    List.length_finRange,f.ys,f.os] at len
  have := f.two
  omega

theorem yo (wy : w ∈ Y) : w ∉ O := by
  intro wo
  have := f.cy w wy
  have := f.co w wo
  omega

theorem jo : j ∉ O := by
  intro h
  have := f.co j h
  have := f.cj
  omega

theorem members (i) : i ∈ Y ∨ i ∈ O ∨ i = j := by
  simpa only [List.mem_append,List.mem_singleton,or_assoc] using
    f.perm.mem_iff.mpr (List.mem_finRange i)

theorem pos (i) : 0 < c i := by
  rcases f.members i with h | h | eq
  · rw [f.cy i h]
    decide
  · rw [f.co i h]
    decide
  rw [eq,f.cj]
  decide

theorem mass (x : Row m) : total x = (Y.map x).sum + (O.map x).sum + x j := by
  rw [total,← (f.perm.map x).sum_nat]
  simp [Nat.add_assoc]

theorem nontrivial : 0 < amount a ∧ amount a < total c := by
  rw [f.mass,Compact.sum_const f.cy,Compact.sum_const f.co,f.ys,f.os,f.cj,amount]
  have := f.two
  have := f.ap
  omega

end Family

end Transfers.AtSum
