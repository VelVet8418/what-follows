import BatchException

/-!
# Which second-row pairs can pass?

A fixed companion leaves only one eligible pair among all columns
avoiding that companion. With two possible companion positions the
eligible pair is unique without any exclusion.
-/

namespace Transfers.Batch

variable {m : Nat} {c x y z w : Row m} {R d A t : Nat} {u v : Int}
variable {E L : List (Fin m)} {p i j a b h : Fin m}

variable {a' b' h' g : Fin m} {A' t' : Nat}

/-- The previously obtained conclusions, with the row names fixed. -/
structure Laws (c : Row m) (R : Nat) (u v : Int)
    (E : List (Fin m)) (p : Fin m) (L : List (Fin m)) :
    Prop extends Bounds c R u v E p L where
  normalize : ∀ {i j a z w}, Boundary p L i j → Jump c R u E z i j a →
    Feasible c R w → Transfer j i z w → Pass c u v w →
    ∃ a' b h, Normal c R u v E p L a' b h (max (z a) (z i)) (min (z a) (z i)) ∧
      v < (↑(other c z b + other c z h) : Int) ∧
      (a ∈ E → a ≠ b → a ≠ h → a' = a) ∧ (a ∈ E → z i < z a → a' = a)
  overlap : ∀ {i j a h z}, Boundary p L i j → Jump c R u E z i j a →
    a ∈ E → h ∈ E → a ≠ h → z h = 0 →
    v < (↑(other c z a + other c z h) : Int) →
    ∃ a', Normal c R u v E p L a' a h (max (z a) (z i)) (min (z a) (z i))
  tail : ∀ {a b h A t}, Normal c R u v E p L a b h A t → ∀ i ∈ L, c i ≤ t
  common : ∀ {a b h A t a' b' h' A' t'}, Normal c R u v E p L a b h A t →
    Normal c R u v E p L a' b' h' A' t' → SamePair b h b' h'

theorem Normal.fresh (n : Normal c R u v E p L a b h A t) (s : Setup c R d u v E p L) :
    ∃ g ∈ E, g ≠ a ∧ g ≠ b ∧ g ≠ h := by
  obtain ⟨g, hg, _⟩ := untouched (Q := []) (rest_nd s.nd a b h) (n.g_pos s)
  exact ⟨g, (mem_rest s.nd).mp hg⟩

theorem SamePair.right (pair : SamePair b h i j) : j = b ∨ j = h := by
  rcases pair with ⟨_, e⟩ | ⟨_, e⟩
  · exact .inr e
  · exact .inl e

theorem SamePair.left (pair : SamePair b h i j) : i = b ∨ i = h := pair.swap.right

theorem SamePair.sum (pair : SamePair b h i j) (x : Row m) :
    x i + x j = x b + x h := by
  rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Nat.add_comm ..

namespace Bounds

variable (bounds : Bounds c R u v E p L) (s : Setup c R d u v E p L)
  (n : Normal c R u v E p L a b h A t)
include bounds s n

theorem strict_dom (hg : g ∈ E) (ga : g ≠ a) (gb : g ≠ b) (gh : g ≠ h) :
    c g < c b := by
  have := n.v_lt
  apply Nat.lt_of_not_ge
  intro high
  have pair := bounds.unique s n hg n.hh ga.symm n.ah gh (by omega)
  exact pair.left.elim gb gh

private theorem no_tail (hi : i ∈ E) (ai : a ≠ i) (mj : j ∉ E)
    (vc : v < (↑(c i + c j) : Int)) : False := by
  obtain ⟨g, hg, ga, gb, gh⟩ := n.fresh s
  by_cases ig : i = g
  · subst i
    have := s.dom b n.hb j mj
    have pair := bounds.unique s n hg n.hb ga.symm n.ab gb (by omega)
    exact pair.left.elim gb gh
  have := s.dom g hg j mj
  have pair := bounds.unique s n hi hg ai ga.symm ig (by omega)
  exact pair.right.elim gb gh

theorem unique_away (ai : a ≠ i) (aj : a ≠ j) (ij : i ≠ j)
    (vc : v < (↑(c i + c j) : Int)) : SamePair b h i j := by
  by_cases hi : i ∈ E
  · by_cases hj : j ∈ E
    · exact bounds.unique s n hi hj ai aj ij vc
    · exact False.elim (bounds.no_tail s n hi ai hj vc)
  by_cases hj : j ∈ E
  · exact False.elim (bounds.no_tail s n hj aj hi (by omega))
  have := s.dom b n.hb i hi
  exact False.elim (bounds.no_tail s n n.hb n.ab hj (by omega))

/-- Each of the two possible companion columns can be removed in turn.
    A pair containing both would still be eligible after replacing one
    of them by b, contradicting the other companion's uniqueness. -/
theorem unique_anywhere (room : A ≤ c p) (ij : i ≠ j)
    (vc : v < (↑(c i + c j) : Int)) : SamePair b h i j := by
  obtain ⟨g, hg, ga, gb, gh⟩ := n.fresh s
  have n' := bounds.relocate s n hg n.hb n.hh gb gh n.bh
    (Nat.le_trans room (s.high g hg)) n.v_lt
  have ag : ¬ v < (↑(c a + c g) : Int) := by
    intro big
    have := bounds.strict_dom s n hg ga gb gh
    have pair := bounds.unique s n' n.ha n.hb ga gb n.ab (by omega)
    exact pair.left.elim n.ab n.ah
  by_cases ai : a = i
  · subst i
    have gj : g ≠ j := fun e => ag (e.symm ▸ vc)
    exact bounds.unique_away s n' ga gj ij vc
  by_cases aj : a = j
  · subst j
    have gi : g ≠ i := by intro e; subst i; omega
    exact bounds.unique_away s n' gi ga ij vc
  exact bounds.unique_away s n ai aj ij vc

theorem necessary (room : A ≤ c p) : Necessary c R v b h := by
  rintro x hx ⟨i, j, ij, pass⟩
  have vc : v < (↑(c i + c j) : Int) := by unfold other at pass; omega
  rw [(bounds.unique_anywhere s n room ij vc).sum] at pass
  exact (pair_pass_iff hx n.k_eq).mp pass

end Bounds

#print axioms Bounds.unique_away
#print axioms Bounds.unique_anywhere
#print axioms Bounds.necessary

end Transfers.Batch
