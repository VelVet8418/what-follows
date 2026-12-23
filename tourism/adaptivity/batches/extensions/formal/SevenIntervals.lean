import SevenStar
namespace Transfers.SevenTight
open SevenSmall SevenPattern
variable {R δ z : Nat} {c : Row 7} {V : Int} {i j k : Col}

theorem Star.broad (g : Star c R V δ) : c 4+c 5 < c 3+δ := by
  apply Nat.lt_of_not_ge
  intro small
  have c1 := g.desc 1 5 (by decide)
  have c2 := g.desc 2 5 (by decide)
  have c3 := g.desc 3 5 (by decide)
  have c4 := g.desc 4 5 (by decide)
  have high := g.room.2 rfl
  have bound := g.small
  have left : 2 ≤ c 1 ∧ c 1 ≤ c 1 := by omega
  have one : (1 : Col) ∈ mid := by decide
  exact mobile_bad (a:=0) (b:=1) (u:=3) (d:=4) (e:=5) (f:=6) (g:=2)
    (by unfold layout; decide) g.pos g.tree
    (g.row (w:=c 5) one (l:=3) (by decide) (by decide) (by decide) (.inl rfl)
      left (by omega) (by omega) (by omega))
    (g.tail_row one left (by omega) (.inl rfl))
    (g.tail_row one left (by omega) (.inr rfl))
    (.inl (g.row (w:=c 2) one (l:=2) (by decide) (by decide) (by decide) (.inl rfl)
      left (by omega) (by omega) (by omega)))

def Interval (c : Row 7) (δ z : Nat) (i : Col) := c i+δ ≤ z ∧ z ≤ c i+c 5

theorem Star.unique (g : Star c R V δ)
    (hi : i ∈ mid) (hj : j ∈ mid) (a : Interval c δ z i) (b : Interval c δ z j) :
    i = j := by
  apply Decidable.byContradiction
  intro ne
  obtain ⟨k,hk,ik,jk,lay⟩ := (by decide : ∀ i j : Col, i ∈ mid → j ∈ mid → i ≠ j →
    ∃ k ∈ mid, i ≠ k ∧ j ≠ k ∧ (cols.map (slots 0 i j 6 4 5 k)).Nodup) i j hi hj ne
  let u := z-c 5
  have broad := g.broad
  have room := g.room.2 rfl
  have cap := g.desc 4 5 (by decide)
  have base (m) (hm : m ∈ mid) := g.desc m 3
    ((by decide : ∀ m : Col, m ∈ mid → m ≤ 3) m hm)
  have ai := base i hi
  have aj := base j hj
  have ak := base k hk
  unfold Interval at a b
  have li : 2 ≤ u ∧ u ≤ c i := by unfold u; omega
  have lj : 2 ≤ u ∧ u ≤ c j := by unfold u; omega
  have ht := g.ratio hi hk ik
  have hs := g.ratio hj hk jk
  have nz := (by decide : ∀ k : Col, k ∈ mid → k ≠ 0) k hk
  have kc := (by decide : mid ⊆ core) hk
  exact fan_bad (a:=0) (b:=i) (u:=j) (d:=6) (e:=4) (f:=5) (g:=k) lay g.pos g.tree
    (g.tail_row hi li (by unfold u; omega) (.inl rfl))
    (g.tail_row hi li (by unfold u; omega) (.inr rfl))
    (g.tail_row hj lj (by unfold u; omega) (.inl rfl))
    (g.tail_row hj lj (by unfold u; omega) (.inr rfl))
    (g.row (w:=c k) hi kc ik nz (.inl rfl) li (by have := g.small; omega)
      (by omega) (by unfold u; omega))
    (g.row (w:=c k) hj kc jk nz (.inl rfl) lj (by have := g.small; omega)
      (by omega) (by unfold u; omega))

theorem Star.strict (g : Star c R V δ) : c 4 < c 3 ∧ c 3 < c 2 ∧ c 2 < c 1 := by
  have := g.broad
  have := g.small
  have := g.desc 2 3 (by decide)
  have := g.desc 1 2 (by decide)
  have neq (i j : Col) (hi : i ∈ mid) (hj : j ∈ mid) (ne : i ≠ j) : c i ≠ c j := by
    intro e
    exact ne (g.unique (z:=c i+δ) hi hj (by unfold Interval; omega) (by unfold Interval; omega))
  have := neq 1 2 (by decide) (by decide) (by decide)
  have := neq 2 3 (by decide) (by decide) (by decide)
  omega

#print axioms Star.strict
#print axioms Star.unique
end Transfers.SevenTight
