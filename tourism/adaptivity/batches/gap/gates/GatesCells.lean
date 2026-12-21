import GatesRows

/-!
# Entries used to distinguish or match replies
-/

namespace Transfers.Gates.Board

open Gap

variable {m : Nat} {s : Board m} {x y : Row m} {i j : Fin m}
variable {X Y Q : List (Fin m)}
variable {a b g h k : Fin m}

theorem gate_pair (hg : g ∈ s.G) (hh : h ∈ s.G) (ne : h ≠ g) :
    i ∈ s.G ↔ i = g ∨ i = h := by
  have sub : [g,h] ⊆ s.G := by simp [List.cons_subset,hg,hh]
  have nd : [g,h].Nodup := by simp [Ne.symm ne]
  have other := reverse_sub nd sub (by simp [s.lenG])
  exact ⟨fun u => by simpa using other u,fun u => sub (by simpa using u)⟩

theorem bigA (hj : j ∈ s.tail) (hi : i ∈ s.A) : 2 ≤ s.rowA a j i := by
  simp only [rowA,trim,List.mem_cons,hi,or_true,↓reduceIte,s.ca _ hi]
  have := s.capT hj
  split <;> omega

theorem tipA (ha : a ∈ s.A) (hj : j ∈ s.tail) : s.rowA a j j = s.c j := by
  have ne : j ≠ a := fun e => s.ta hj (e.symm ▸ ha)
  simp [rowA,trim,ne]

theorem zeroA (hi : i ∈ s.tail) (ne : i ≠ j) : s.rowA a j i = 0 := by
  simp [rowA,trim,s.ta hi,ne]

theorem atB (hi : i ∈ s.B) : s.rowB g j i = s.n + 4 := by
  simp [rowB,trim,hi,s.cb _ hi]

theorem atG (hg : g ∈ s.G) : s.rowB g j g = 3 := by
  simp [rowB,trim,s.cg _ hg]

theorem atO (hj : j ∈ s.O) : s.rowB g j j = 2 := by
  simp [rowB,trim,s.co _ hj]

theorem zeroG (hi : i ∈ s.G) (hj : j ∈ s.O) (ne : i ≠ g) : s.rowB g j i = 0 := by
  have ij : i ≠ j := fun e => s.tg (s.in_tail.mpr (.inl hj)) (e ▸ hi)
  have ib : i ∉ s.B := fun b => s.bg b hi
  simp [rowB,trim,ij,ne,ib]

theorem zeroO (hi : i ∈ s.tail) (hg : g ∈ s.G) (ne : i ≠ j) : s.rowB g j i = 0 := by
  have ig : i ≠ g := fun e => s.tg hi (e.symm ▸ hg)
  simp [rowB,trim,ne,ig,s.tb hi]

theorem bigD (hi : i ∈ s.side) : 2 ≤ s.rowD g i := by
  simp only [rowD,trim,hi,↓reduceIte]
  have := s.capC (s.split.mpr (.inl hi))
  split <;> omega

theorem zeroD (hi : i ∉ s.side) : s.rowD g i = 0 := by simp [rowD,trim,hi]

theorem atV (ha : a ∈ s.A) : s.rowV b a a = s.n + 3 := by
  simp [rowV,trim,s.ca _ ha]

theorem gateV (hb : b ∈ s.B) (hg : g ∈ s.G) : s.rowV b a g = 3 := by
  have ne : g ≠ b := fun e => s.bg hb (e ▸ hg)
  have mem := (List.mem_erase_of_ne ne).mpr (s.in_side.mpr (.inr hg))
  simp [rowV,trim,mem,s.cg _ hg]

theorem atVB (hi : i ∈ s.B) (ne : i ≠ b) : s.rowV b a i = s.n + 4 := by
  have mem := (List.mem_erase_of_ne ne).mpr (s.in_side.mpr (.inl hi))
  simp [rowV,trim,mem,s.cb _ hi]

theorem zeroVB (hb : b ∈ s.B) (ha : a ∈ s.A) : s.rowV b a b = 0 := by
  have ba : b ≠ a := fun e => s.ab ha (e ▸ hb)
  simp [rowV,trim,ba,s.ndP.not_mem_erase]

theorem zeroV (hi : i ∈ s.A) (ne : i ≠ a) : s.rowV b a i = 0 := by
  have ip : i ∉ s.side.erase b := fun h => s.ap hi (List.mem_of_mem_erase h)
  simp [rowV,trim,ne,ip]

theorem swapO (h : j ∉ Q) (h' : k ∉ Q) :
    Agree Q (s.rowB g j) (s.rowB g k) := by
  intro i hi
  have ne : i ≠ j := fun e => h (e ▸ hi)
  have ne' : i ≠ k := fun e => h' (e ▸ hi)
  simp [rowB,trim,ne,ne']

theorem swapG (u : g ∉ Q) (v : h ∉ Q) :
    Agree Q (s.rowB g j) (s.rowB h j) := by
  intro i hi
  have ne : i ≠ g := fun e => u (e ▸ hi)
  have ne' : i ≠ h := fun e => v (e ▸ hi)
  simp [rowB,trim,ne,ne']

theorem swapV (u : a ∉ Q) (v : k ∉ Q) :
    Agree Q (s.rowV b a) (s.rowV b k) := by
  intro i hi
  have ne : i ≠ a := fun e => u (e ▸ hi)
  have ne' : i ≠ k := fun e => v (e ▸ hi)
  simp [rowV,trim,ne,ne']

#print axioms gate_pair
#print axioms bigA
#print axioms bigD
#print axioms gateV
#print axioms swapG
#print axioms swapV

end Transfers.Gates.Board
