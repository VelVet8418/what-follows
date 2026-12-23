import SevenStarShort
namespace Transfers.SevenTight
open SevenSmall
variable {R δ : Nat} {c x y : Row 7} {V : Int} {W : List Col}

theorem clipped (y : Row 7) (s : Nat) (low : ∀ i, i ∉ four → y i ≤ s)
    (nd : W.Nodup) (len : W.length = 3) :
    ∃ i ∈ four, mass y W ≤ mass (fun j => max s (y j)) (four.erase i) := by
  obtain ⟨i,hi,miss⟩ := untouched (Q:=W) (by decide : four.Nodup)
    (by rw [len]; decide)
  let u : Row 7 := fun j => if j = i then 0 else max s (y j)
  have large : ∀ j ∈ four.erase i, s ≤ u j := by
    intro j hj
    have ne := ((by decide : four.Nodup).mem_erase_iff.mp hj).1
    simp [u,ne] <;> omega
  have small : ∀ j, j ∉ four.erase i → u j ≤ s := by
    intro j hj
    by_cases ne : j = i
    · simp [u,ne]
    have out : j ∉ four := fun h => hj ((List.mem_erase_of_ne ne).mpr h)
    simp [u,ne,low j out]
  have sub := Six.sum_mono y u W (by
    intro j hj
    have ne : j ≠ i := fun e => miss (e ▸ hj)
    simp [u,ne] <;> omega)
  have n := (by decide : four.Nodup).erase i
  have ub := OrderedGap.top_bound n large small nd (by rw [List.length_erase_of_mem hi,len]; decide)
  have eq : (four.erase i).map u = (four.erase i).map (fun j => max s (y j)) := by
    apply List.map_congr_left
    intro j hj
    have ne := ((by decide : four.Nodup).mem_erase_iff.mp hj).1
    simp [u,ne] <;> omega
  rw [eq] at ub
  exact ⟨i,hi,Nat.le_trans sub ub⟩

theorem Star.long_base (g : Star c R V δ) (hx : Feasible c R x)
    (yes : label c R V x = true) (active : 0 < x 0) (empty : x 4 = 0)
    (long : x 0+c 4+c 5 < R) :
    x 5+x 6 ≤ c 5 ∧ 1 < x 1+x 2+x 3 ∧
    (x 1=0 ∨ x 2=0 ∨ x 3=0) ∧
    (0 < x 5+x 6 → (x 1 = 0 ∨ x 2 = 0) ∧ (x 1 = 0 ∨ x 3 = 0) ∧
      (x 2 = 0 ∨ x 3 = 0)) := by
  have total := hx.2
  have := total7 x
  have := hx.1 5
  have := hx.1 6
  have := g.desc 4 5 (by decide)
  have := g.desc 5 6 (by decide)
  have := g.room.2 rfl
  have any : x 1+x 2+x 3 > 0 := by omega
  have three (i j k : Col) (nd : [(0 : Col),i,j,k].Nodup) : x i=0 ∨ x j=0 ∨ x k=0 := by
    apply Decidable.byContradiction
    intro bad
    apply no_four hx yes nd rfl
    intro l hl
    simp at hl
    rcases hl with rfl|rfl|rfl|rfl <;> omega
  have tail (i : Col) (hi : i ∈ mid) := three i 5 6
    ((by decide : ∀ i : Col, i ∈ mid → [0,i,5,6].Nodup) i hi)
  have only : x 5 = 0 ∨ x 6 = 0 := by
    have := tail 1 (by decide)
    have := tail 2 (by decide)
    have := tail 3 (by decide)
    omega
  refine ⟨by omega,by omega,three 1 2 3 (by decide),?_⟩
  intro p
  have pair (i j : Col) (nd : [(0 : Col),i,j,5].Nodup) (nd' : [(0 : Col),i,j,6].Nodup) :
      x i = 0 ∨ x j = 0 := by
    have := three i j 5 nd
    have := three i j 6 nd'
    omega
  exact ⟨pair 1 2 (by decide) (by decide),pair 1 3 (by decide) (by decide),
    pair 2 3 (by decide) (by decide)⟩

#print axioms clipped
#print axioms Star.long_base
end Transfers.SevenTight
