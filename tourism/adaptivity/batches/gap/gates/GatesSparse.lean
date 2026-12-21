import GatesBranch

/-!
# Cases B and C. Two ways a first list can miss a whole block
-/

namespace Transfers.Gates.Board

open Gap

variable {m : Nat} {s : Board m} {x y : Row m} {i j : Fin m}
variable {X Y Q : List (Fin m)}
variable {q : List (Fin m)} {a b g h k l : Fin m}

/-- A zero first reply can be shared by types III, IV and V. -/
theorem Short.no_side (small : s.Short q) (skip : ∀ i ∈ s.side, i ∉ q)
    (ha : a ∈ s.A) (ma : a ∉ q) : False := by
  obtain ⟨b,hb⟩ := s.someB
  obtain ⟨g,hg⟩ := s.someG
  have gp := s.in_side.mpr (.inr hg)
  have bp := s.in_side.mpr (.inl hb)
  have d := goodD hg
  obtain ⟨Q,r⟩ := small _ d
  have outside (i) (hi : i ∈ q) : i ∉ s.side := fun h => skip _ h hi
  have sameV (k) (mk : k ∉ q) : Agree q (s.rowV b k) (s.rowD g) := by
    intro i hi
    have ne : i ≠ k := fun e => mk (e ▸ hi)
    have off : i ∉ s.side.erase b := fun h => outside _ hi (List.mem_of_mem_erase h)
    rw [zeroD (outside _ hi)]
    simp [rowV,trim,ne,off]
  have sameB (j) (mj : j ∉ q) : Agree q (s.rowB g j) (s.rowD g) := by
    intro i hi
    have ne : i ≠ j := fun e => mj (e ▸ hi)
    have ig : i ≠ g := fun e => outside _ hi (e.symm ▸ gp)
    have ib : i ∉ s.B := fun h => outside _ hi (s.in_side.mpr (.inl h))
    rw [zeroD (outside _ hi)]
    simp [rowB,trim,ne,ig,ib]
  have self : Agree q (s.rowD g) (s.rowD g) := fun _ _ => rfl
  have need := r.pair (i := g) d (goodV hb ha) self (sameV _ ma)
    (Nat.lt_of_lt_of_le (by decide : 0 < 2) (bigD gp))
    (by rw [gateV hb hg]; decide)
    (Nat.lt_of_lt_of_le (by decide : 0 < 2) (bigD bp)) (zeroVB hb ha)
  have P : s.side ⊆ Q := fun _ h => need _ (bigD h)
  have seen := P gp
  refine r.over ?_ P ?_
  · intro k hk
    by_cases ask : k ∈ q
    · exact r.inc ask
    have all := r.seen (goodV hb hk) (sameV _ ask) seen (by rw [gateV hb hg]; decide)
    exact (needV hb hk all).2
  intro k hk
  by_cases ask : k ∈ q
  · exact r.inc ask
  have all := r.seen (goodB hg hk) (sameB _ ask) seen (by rw [atG hg]; decide)
  exact (needB hg hk all).2.2

theorem Branch.one_left (r : s.Branch q Q x)
    (a : s.A ⊆ Q) (g : s.G ⊆ Q) (hj : j ∈ s.tail)
    (only : ∀ k ∈ s.tail, k ∉ q → k = j) : False := by
  have nd := paired s.ndA s.ndG (fun _ => s.ag)
  have incl : s.A ++ s.G ⊆ Q := List.append_subset.mpr ⟨a,g⟩
  have t : s.tail.erase j ⊆ Q := by
    intro i hi
    have ⟨ne,mem⟩ := s.ndT.mem_erase_iff.mp hi
    exact r.inc (Decidable.byContradiction fun h => ne (only i mem h))
  have full := paired nd (s.ndT.erase j) (by
    intro i hi ht
    have mem := List.mem_of_mem_erase ht
    rcases List.mem_append.mp hi with ha | hg
    · exact s.ta mem ha
    exact s.tg mem hg)
  have le := full.length_le_of_subset (List.append_subset.mpr ⟨incl,t⟩)
  rw [List.length_append,List.length_append,s.lenA,s.lenG,
    List.length_erase_of_mem hj,tail,List.length_append] at le
  have := r.short
  unfold price depth at this
  omega

theorem Short.no_A (small : s.Short q) (skip : ∀ i ∈ s.A, i ∉ q)
    (hj : j ∈ s.tail) (only : ∀ k ∈ s.tail, k ∉ q → k = j) : False := by
  obtain ⟨b,hb⟩ := s.someB
  obtain ⟨g,hg⟩ := s.someG
  obtain ⟨a,ha⟩ := s.someA
  obtain ⟨Q,r⟩ := small _ (goodV hb ha)
  have need (k) (hk : k ∈ s.A) : s.G ⊆ Q ∧ k ∈ Q := by
    obtain ⟨l,hl,ne⟩ := remaining hk s.ndA (by rw [s.lenA]; exact s.large)
    exact needV hb hk (r.pair (i := g) (goodV hb hk) (goodV hb hl)
      (swapV (skip k hk) (skip a ha)) (swapV (skip l hl) (skip a ha))
      (by rw [gateV hb hg]; decide) (by rw [gateV hb hg]; decide)
      (by rw [atV hk]; omega) (zeroV hk ne.symm))
  exact r.one_left (fun i h => (need i h).2) (need a ha).1 hj only

#print axioms Short.no_side
#print axioms Branch.one_left
#print axioms Short.no_A

end Transfers.Gates.Board
