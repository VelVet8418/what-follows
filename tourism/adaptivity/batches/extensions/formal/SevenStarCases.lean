import SevenStarPeak
namespace Transfers.SevenTight
open SevenSmall
variable {R δ : Nat} {c x : Row 7} {V : Int}

def Options (c x : Row 7) (δ : Nat) :=
  let t := x 5+x 6
  c 1+δ ≤ x 1+t ∨ c 2+δ ≤ x 2+t ∨ c 3+δ ≤ x 3+t ∨
  c 1+c 2+δ ≤ x 1+x 2+t+c 4 ∨ c 1+c 3+δ ≤ x 1+x 3+t+c 4 ∨
  c 2+c 3+δ ≤ x 2+x 3+t+c 4

theorem Star.options (g : Star c R V δ) (hx : Feasible c R x)
    (yes : label c R V x = true) (active : 0 < x 0) (empty : x 4 = 0)
    (long : x 0+c 4+c 5 < R) : Options c x δ := by
  obtain ⟨_,big,zero,_⟩ := g.long_base hx yes active empty long
  obtain ⟨_,W,nd,len,high⟩ := voteN_true.mp yes
  have low (i) (hi : i ∉ four) : other c x i ≤ c 4 :=
    Nat.le_trans (Nat.sub_le _ _) (g.desc 4 i ((by decide : ∀ i : Col, i ∉ four → 4 ≤ i) i hi))
  obtain ⟨i,hi,ub⟩ := clipped (other c x) (c 4) low nd len
  let y := fun j => max (c 4) (other c x j)
  have pass : V ≤ (mass y (four.erase i) : Int) := by
    change V-1 < (mass (other c x) W : Int) at high
    unfold y; omega
  have joint := g.joint
  simp only [mass,four,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at joint
  have sh := g.short
  have le := g.small
  have total := hx.2
  have := total7 x
  have := hx.1 0
  have := hx.1 1
  have := hx.1 2
  have := hx.1 3
  have order := g.strict
  have y0 : y 0 = c 0-x 0 := by unfold y other; omega
  have better : V ≤ (↑(y 0+y 1+y 2) : Int) ∨ V ≤ (↑(y 0+y 1+y 3) : Int) ∨
      V ≤ (↑(y 0+y 2+y 3) : Int) := by
    simp [four] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · change V ≤ (↑(y 1+(y 2+(y 3+0))) : Int) at pass
      unfold y other at pass ⊢
      omega
    · change V ≤ (↑(y 0+(y 2+(y 3+0))) : Int) at pass
      exact .inr (.inr (by omega))
    · change V ≤ (↑(y 0+(y 1+(y 3+0))) : Int) at pass
      exact .inr (.inl (by omega))
    change V ≤ (↑(y 0+(y 1+(y 2+0))) : Int) at pass
    exact .inl (by omega)
  unfold Options
  rw [y0] at better
  unfold y other at better
  rcases better with a|a|a <;> omega

def TailCase (c x : Row 7) (δ R : Nat) (i : Col) :=
  Interval c δ (R-x 0) i ∧ 0 < x i ∧ 0 < x 5+x 6 ∧ R=x 0+x i+x 5+x 6

def PairCase (c x : Row 7) (δ R : Nat) (i j : Col) :=
  c i+c j+δ ≤ R-x 0+c 4 ∧ 0 < x i ∧ 0 < x j ∧ R=x 0+x i+x j

theorem Star.cases_long (g : Star c R V δ) (hx : Feasible c R x)
    (yes : label c R V x = true) (active : 0 < x 0) (empty : x 4 = 0)
    (long : x 0+c 4+c 5 < R) :
    (∃ i ∈ mid, TailCase c x δ R i) ∨ (∃ i ∈ mid, ∃ j ∈ mid, i ≠ j ∧ PairCase c x δ R i j) := by
  obtain ⟨tail,_,zero,few⟩ := g.long_base hx yes active empty long
  have options := g.options hx yes active empty long
  have sh := g.broad
  have order := g.strict
  have pos := g.gap
  have := hx.1 1
  have := hx.1 2
  have := hx.1 3
  have := g.desc 4 5 (by decide)
  have := hx.2
  have := total7 x
  unfold Options at options
  rcases options with h|h|h|h|h|h
  · exact .inl ⟨1,by decide,by unfold TailCase Interval; omega⟩
  · exact .inl ⟨2,by decide,by unfold TailCase Interval; omega⟩
  · exact .inl ⟨3,by decide,by unfold TailCase Interval; omega⟩
  · exact .inr ⟨1,by decide,2,by decide,by decide,by unfold PairCase; omega⟩
  · exact .inr ⟨1,by decide,3,by decide,by decide,by unfold PairCase; omega⟩
  exact .inr ⟨2,by decide,3,by decide,by decide,by unfold PairCase; omega⟩

#print axioms Star.cases_long
end Transfers.SevenTight
