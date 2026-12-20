import BCommonTail
import BCommonPlay

/-!
# Commonality of the second-row witness

Use the larger t, so both companion positions have enough room for
the same first-row value. Fixed-companion uniqueness makes each
different pair contain the other companion. Comparing the remaining
capacities shows that the two pairs then share their third column.
-/

namespace Transfers.Batch

variable {m : Nat} {c x y z r : Row m} {R d A t : Nat} {u v : Int}
  {E L M D C Q W : List (Fin m)} {p i j a b h : Fin m}

variable {a' b' h' : Fin m} {A' t' : Nat}

namespace Common

/-- If the other companion is absent from the first pair, that pair
is also eligible with the other companion. -/
private theorem includes_other (s : Setup c R d u v E p L) (bounds : Bounds c R u v E p L)
    (n : Normal c R u v E p L a b h A t)
    (n' : Normal c R u v E p L a' b' h' A t) (diff : ¬ SamePair b h b' h') :
    ∃ r, Normal c R u v E p L a r a' A t := by
  by_cases first : a' = b
  · subst a'
    exact ⟨h, n.swap⟩
  by_cases last : a' = h
  · subst a'
    exact ⟨b, n⟩
  exact False.elim (diff (bounds.unique s n' n.hb n.hh first last n.bh n.v_lt).symm)

/-- The larger of the two candidate remaining columns also qualifies
in the other pair. Its identity is then forced by uniqueness. -/
private theorem compare (s : Setup c R d u v E p L) (bounds : Bounds c R u v E p L)
    (n : Normal c R u v E p L a b h A t)
    (n' : Normal c R u v E p L h b' a A t) (le : c b ≤ c b') : b = b' := by
  have vc : v < (↑(c b' + c h) : Int) := by
    have := n.v_lt
    omega
  have same := bounds.unique s n n'.hb n.hh n'.bh.symm n.ah n'.ab.symm vc
  rcases same with first | last
  · exact first.1.symm
  · exact False.elim (n'.ab last.1.symm)

private theorem equal_parameters (s : Setup c R d u v E p L)
    (bounds : Bounds c R u v E p L) (n : Normal c R u v E p L a b h A t)
    (n' : Normal c R u v E p L a' b' h' A t) : SamePair b h b' h' := by
  by_cases mobile : A ≤ t + 1
  · exact bounds.mobile n n' mobile
  apply Classical.byContradiction
  intro diff
  obtain ⟨r, first⟩ := includes_other s bounds n n' diff
  obtain ⟨q, second⟩ := includes_other s bounds n' n (fun e => diff e.symm)
  have eq : r = q := by
    rcases Nat.le_total (c r) (c q) with le | le
    · exact compare s bounds first second le
    · exact (compare s bounds second first le).symm
  subst q
  exact clash s bounds first second (Nat.lt_of_not_ge mobile)

private theorem ordered (s : Setup c R d u v E p L) (bounds : Bounds c R u v E p L)
    (n : Normal c R u v E p L a b h A t)
    (n' : Normal c R u v E p L a' b' h' A' t') (le : t' ≤ t) :
    SamePair b h b' h' := by
  have fit : A ≤ c a' := by
    have := n.cap
    have := n'.cap
    have := n'.fit
    omega
  have other := bounds.relocate s n n'.ha n'.hb n'.hh n'.ab n'.ah n'.bh fit n'.v_lt
  exact equal_parameters s bounds n other

end Common

/-- All normal configurations of the same instance and row orientation
use one unordered pair for their second-row witness. -/
theorem common_pair (s : Setup c R d u v E p L) (bounds : Bounds c R u v E p L)
    (n : Normal c R u v E p L a b h A t)
    (n' : Normal c R u v E p L a' b' h' A' t') :
    SamePair b h b' h' := by
  rcases Nat.le_total t' t with le | le
  · exact Common.ordered s bounds n n' le
  · exact (Common.ordered s bounds n' n le).symm

#print axioms small_tail
#print axioms common_pair

end Transfers.Batch
