import RoutePlan

/-!
# Two families of accepting inputs

On a primary route, place two in any column of Z or O.
On a regular route, fill a column of O or L and subtract the
excess above one from a designated route position.
-/
namespace Transfers.OrderedGap.Board
open Gap
variable {m : Nat} {d : Board m} {P : List (Fin m)} {j a i : Fin m}

def mainRow (d : Board m) (P : List (Fin m)) (j : Fin m) : Row m := fun i =>
  if i = j then 2 else if i ∈ P then d.c i else 0

def altRow (d : Board m) (P : List (Fin m)) (a j : Fin m) : Row m := fun i =>
  if i = j then d.c j
  else if i ∈ P then (if i = a then d.c i + 1 - d.c j else d.c i)
  else 0

theorem main_pattern (r : d.Route P) (prim : d.Primary P) (hj : j ∈ d.middle) :
    d.OK (d.mainRow P j) ∧ d.Yes (d.mainRow P j) ∧
    (∀ i ∈ P, 2 ≤ d.mainRow P j i) ∧ d.mainRow P j j = 2 := by
  let x := d.mainRow P j
  have miss : j ∉ P := fun h => d.midH hj (r.sub h)
  have tip : x j = 2 := by simp [x,mainRow]
  have onP (i) (hi : i ∈ P) : x i = d.c i := by
    have ne : i ≠ j := fun e => miss (e ▸ hi)
    simp [x,mainRow,hi,ne]
  have cap (i) : x i ≤ d.c i := by
    by_cases ij : i = j
    · rw [ij,tip]; exact (d.mid hj).1
    simp only [x,mainRow,ite_eq_right ij]
    split <;> omega
  have off (i) (h : i ∉ j :: P) : x i = 0 := by
    simp only [List.mem_cons,not_or] at h
    simp [x,mainRow,h.1,h.2]
  have sum : x j + (P.map x).sum = d.S + 1 := by
    rw [List.map_congr_left onP,tip]
    unfold Primary at prim
    omega
  have ok : d.OK x :=
    ⟨cap,(Batch.total_supported (List.nodup_cons.mpr ⟨miss,r.nd⟩) off).trans sum⟩
  refine ⟨ok,pass ok r (d.midH hj) (fun _ => prim) sum,?_,tip⟩
  intro i hi
  change 2 ≤ x i
  rw [onP _ hi]
  have := d.high _ (r.sub hi)
  omega

theorem on_alt (r : d.Route P) (hj : j ∈ d.outside) (hi : i ∈ P) :
    d.altRow P a j i = if i = a then d.c i + 1 - d.c j else d.c i := by
  have ne : i ≠ j := fun e => d.notH hj (r.sub (e ▸ hi))
  simp [altRow,ne,hi]

theorem alt_pattern (r : d.Route P) (reg : d.Regular P) (ha : a ∈ P) (hj : j ∈ d.outside) :
    d.OK (d.altRow P a j) ∧ d.Yes (d.altRow P a j) ∧
    (∀ i ∈ P, 2 ≤ d.altRow P a j i) ∧ d.altRow P a j j = d.c j := by
  let x := d.altRow P a j
  have miss : j ∉ P := fun h => d.notH hj (r.sub h)
  have span := d.small hj
  have tip : x j = d.c j := by simp [x,altRow]
  have cap (i) : x i ≤ d.c i := by
    by_cases hi : i ∈ P
    · unfold x
      rw [on_alt r hj hi]
      split <;> omega
    by_cases ij : i = j
    · rw [ij,tip]; omega
    simp [x,altRow,hi,ij]
  have off (i) (h : i ∉ j :: P) : x i = 0 := by
    simp only [List.mem_cons,not_or] at h
    simp [x,altRow,h.1,h.2]
  have sum : x j + (P.map x).sum = d.S + 1 := by
    have same (i) (hi : i ∈ P.erase a) : x i = d.c i := by
      have ⟨ne,h⟩ := r.nd.mem_erase_iff.mp hi
      unfold x
      rw [on_alt r hj h,ite_eq_right ne]
    have aa : x a = d.c a + 1 - d.c j := by simp [x,on_alt r hj ha]
    rw [tip,Batch.list_mass x ha,List.map_congr_left same,aa]
    unfold Regular at reg
    rw [Batch.list_mass d.c ha] at reg
    have := d.high _ (r.sub ha)
    omega
  have ok : d.OK x :=
    ⟨cap,(Batch.total_supported (List.nodup_cons.mpr ⟨miss,r.nd⟩) off).trans sum⟩
  refine ⟨ok,pass ok r (d.notH hj)
    (fun h => False.elim (d.tc hj (List.mem_append.mpr (.inr h)))) sum,?_,tip⟩
  intro i hi
  rw [on_alt r hj hi]
  have := d.high _ (r.sub hi)
  split <;> omega

#print axioms main_pattern
#print axioms alt_pattern

end Transfers.OrderedGap.Board
