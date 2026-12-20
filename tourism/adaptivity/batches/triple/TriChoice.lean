import TriChoiceEdge

/-!
# Choosing between the omitted column and the boundary column

If the full prefix is sufficient, restoring its omitted column always
works. Otherwise a common omitted column serves both row namings.
-/

namespace Transfers.Triple

variable {m R d : Nat} {c x y z : Row m} {u v : Int}
  {E L : List (Fin m)} {p b : Fin m}

private theorem restore (nd : E.Nodup) (ay : Agree (E.erase b) y x)
    (az : Agree (E.erase b) z x) (eq : y b = z b) : Agree E y z := by
  intro i hi
  by_cases same : i = b
  · rw [same,eq]
  exact (ay.trans az.symm) i (nd.mem_erase_iff.mpr ⟨same,hi⟩)

theorem select
    (all : ∀ {R : Nat} {u v : Int}, Setup c R d u v E p L → Laws c R d u v E p L)
    (s : Setup c R d u v E p L)
    (next : Sufficient c R (voteN c 3 3 u v) (E ++ [p])) :
    ∃ b ∈ E.take 5, BatchChoice c R (voteN c 3 3 u v) E p b := by
  by_cases works : Sufficient c R (voteN c 3 3 u v) E
  · obtain ⟨b,hb,_⟩ := untouched (Q := []) ((List.take_sublist 5 E).nodup s.nd)
      (by rw [List.length_take_of_le s.five, List.length_nil]; decide)
    refine ⟨b,hb,fun _ _ => .inl ?_⟩
    exact fun y z hy hz ay az eq => works y z hy hz (restore s.nd ay az eq)
  obtain ⟨x,hx⟩ : ∃ x, Feasible c R x := by
    apply Classical.byContradiction
    intro none
    exact works fun x _ hx _ _ => False.elim (none ⟨x,hx⟩)
  have rev := s.reverse hx
  obtain ⟨b,hb,first,second⟩ := Selection.column s rev (all s) (all rev)
  refine ⟨b,hb,?_⟩
  intro a _
  by_cases ask : DecidesOn c R (voteN c 3 3 u v) (E.erase b) a b
  · exact .inl ask
  right
  apply Classical.byContradiction
  intro no
  apply ask
  intro y z hy hz ay az eq
  apply Decidable.byContradiction
  intro flip
  have ok := Selection.edge s (all s) (all rev) first second next hy hz
    (restore s.nd ay az eq) flip
  exact no (fun _ _ hr ht ar at' same =>
    ok _ _ hr ht (ar.trans az.symm) (at'.trans az.symm) same)

#print axioms select

end Transfers.Triple
