import BatchSharpMoves

/-!
# One difficult transcript for every first list

If no candidate is hidden, put two on a visible candidate. Otherwise
zero replies work when two high columns are hidden or when both A and
E are hidden. All remaining cases have a visible B or C on which to
put three, and at least one of A and E is also visible.
-/

namespace Transfers.BatchSharp

variable {m q : Nat} {c x y z : Row m} {A B C E i j k l r : Fin m}
  {G Q : List (Fin m)}

namespace Family

variable (fam : Family c q A B C E G)
include fam

/-- When neither member of the pair is a candidate, at least one
    member is a high column. The anchor k may be visible or hidden. -/
private theorem no_candidate_pair (hk : k ∈ G) (same : Agree Q (mark k 2) z)
    (mi : i ∉ Q) (mj : j ∉ Q) (ij : i ≠ j) (gi : i ∉ G) (gj : j ∉ G) :
    Flip c 5 (vote c 4 5) Q z i j := by
  have ik : i ≠ k := fun e => gi (e ▸ hk)
  have jk : j ≠ k := fun e => gj (e ▸ hk)
  rcases fam.member i with hi | rfl | hg
  · exact fam.high_flip hi hk ij jk mi same
  · rcases fam.member j with hj | eq | hg
    · exact (fam.high_flip hj hk ij.symm ik mj same).symm
    · exact False.elim (ij eq.symm)
    · exact False.elim (gj hg)
  · exact False.elim (gi hg)

private theorem zero_hard (hg : k ∈ G) (miss : k ∉ Q)
    (reserve : ∀ j, j ∉ Q →
      (∃ l, high A B C l ∧ l ∉ Q ∧ j ≠ l) ∨ (j = A ∧ E ∉ Q)) :
    Hard c 5 (vote c 4 5) Q (zero m) := by
  have candidate (i j) (hi : i ∈ G) (mi : i ∉ Q) (mj : j ∉ Q) (ij : i ≠ j) :
      Flip c 5 (vote c 4 5) Q (zero m) i j := by
    rcases reserve j mj with ⟨l,hl,ml,jl⟩ | ⟨rfl,me⟩
    · exact fam.candidate_flip hi hl ij jl mi (hidden_mark ml 3)
    · exact (fam.four_flip mj me ij.symm (fam.eg hi).symm).symm
  intro i j mi mj ij
  by_cases gi : i ∈ G
  · exact candidate i j gi mi mj ij
  by_cases gj : j ∈ G
  · exact (candidate j i gj mj mi ij.symm).symm
  exact fam.no_candidate_pair hg (hidden_mark miss 2) mi mj ij gi gj

private theorem visible_hard (hb : B ∈ Q) (some : A ∈ Q ∨ E ∈ Q) :
    Hard c 5 (vote c 4 5) Q (mark B 3) := by
  have left (i) (mi : i ∉ Q) (hi : ¬ (i = C ∨ i ∈ G)) : i = A ∨ i = E := by
    rcases fam.member i with (ha | eq | hc) | he | hg
    · exact .inl ha
    · exact False.elim (mi (eq ▸ hb))
    · exact False.elim (hi (.inl hc))
    · exact .inr he
    · exact False.elim (hi (.inr hg))
  intro i j mi mj ij
  by_cases first : i = C ∨ i ∈ G
  · exact fam.visible_b hb first mi mj ij
  by_cases second : j = C ∨ j ∈ G
  · exact (fam.visible_b hb second mj mi ij.symm).symm
  have li := left i mi first
  have lj := left j mj second
  rcases some with ha | he
  · have ie := li.resolve_left (fun eq => mi (eq ▸ ha))
    have je := lj.resolve_left (fun eq => mj (eq ▸ ha))
    exact False.elim (ij (ie.trans je.symm))
  · have ia := li.resolve_right (fun eq => mi (eq ▸ he))
    have ja := lj.resolve_right (fun eq => mj (eq ▸ he))
    exact False.elim (ij (ia.trans ja.symm))

theorem difficult (Q : List (Fin m)) : ∃ z, Hard c 5 (vote c 4 5) Q z := by
  by_cases cand : ∃ k ∈ G, k ∉ Q
  · obtain ⟨k,hg,miss⟩ := cand
    by_cases vis : A ∈ Q ∨ E ∈ Q
    · by_cases hb : B ∈ Q
      · exact ⟨_, fam.visible_hard hb vis⟩
      by_cases hc : C ∈ Q
      · exact ⟨_, fam.swap.visible_hard hc vis⟩
      refine ⟨_, fam.zero_hard hg miss ?_⟩
      intro j _
      left
      by_cases jb : j = B
      · exact ⟨C, .inr (.inr rfl), hc, jb ▸ fam.bc⟩
      · exact ⟨B, .inr (.inl rfl), hb, jb⟩
    · obtain ⟨ma,me⟩ := not_or.mp vis
      refine ⟨_, fam.zero_hard hg miss ?_⟩
      intro j _
      by_cases ja : j = A
      · exact .inr ⟨ja, me⟩
      · exact .inl ⟨A, .inl rfl, ma, ja⟩
  · obtain ⟨k,hk⟩ := fam.nonempty
    refine ⟨mark k 2, ?_⟩
    intro i j mi mj ij
    exact fam.no_candidate_pair hk (fun _ _ => rfl) mi mj ij
      (fun hi => cand ⟨i,hi,mi⟩) (fun hj => cand ⟨j,hj,mj⟩)

theorem expensive :
    TwoBatchMinimum c 5 (vote c 4 5) (q + 3) ∧ Minimum c 5 (vote c 4 5) (q + 3) := by
  have eq : m - 1 = q + 3 := by rw [fam.dim]; omega
  rw [← eq]
  exact hard_minima E fam.feasible fam.difficult

end Family

#print axioms Family.difficult
#print axioms Family.expensive

end Transfers.BatchSharp
