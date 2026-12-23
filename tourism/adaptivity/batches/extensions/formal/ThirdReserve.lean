import SupportBound

/-!
# Reserving the penultimate candidate

A family of rows agrees with a common background except at a single
variable position. Either the tree leaves two such positions unasked,
or a positive reply can be given with at most one other candidate left.
-/
namespace Transfers.ThirdPosition

variable {m : Nat} {E Q : List (Fin m)} {i j l : Fin m}
variable {x y : Row m} {t : Tree m}

def TwoFree (E Q : List (Fin m)) : Prop :=
  ∃ a ∈ E, ∃ b ∈ E, a ≠ b ∧ a ∉ Q ∧ b ∉ Q

theorem two_free (nd : E.Nodup) (size : 2 ≤ E.length) : TwoFree E [] := by
  cases E with
  | nil => simp at size
  | cons a tail =>
    cases tail with
    | nil => simp at size
    | cons b tail =>
      have ne := (List.nodup_cons.mp nd).1
      exact ⟨a,by simp,b,by simp,fun eq => ne (by simp [eq]),by simp⟩

theorem reserve (X : Fin m → Row m) (base : Row m)
    (same : ∀ p ∈ E, ∀ a, a ≠ p → X p a = base a)
    (tree : Tree m) (room : TwoFree E Q) :
    ∃ p ∈ E, ∃ q ∈ E, p ≠ q ∧ p ∉ Q ∧
      let L := Q ++ tree.path (X p)
      (p ∉ L ∧ q ∉ L) ∨ (p ∈ L ∧ E ⊆ q :: L) := by
  induction tree generalizing Q with
  | leaf =>
    obtain ⟨p,hp,q,hq,ne,a,b⟩ := room
    exact ⟨p,hp,q,hq,ne,a,Or.inl (by simp [Tree.path,a,b])⟩
  | ask i next ih =>
    by_cases many : TwoFree E (Q ++ [i])
    · obtain ⟨p,hp,q,hq,ne,miss,ok⟩ := ih (base i) many
      have away : i ≠ p := fun e => miss (by simp [e])
      refine ⟨p,hp,q,hq,ne,fun h => miss (by simp [h]),?_⟩
      rw [Tree.path,same p hp i away]
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using ok
    have pair : i ∈ E ∧ i ∉ Q ∧ ∃ q ∈ E, i ≠ q ∧ q ∉ Q := by
      obtain ⟨a,ha,b,hb,ne,freeA,freeB⟩ := room
      by_cases left : i = a
      · subst a; exact ⟨ha,freeA,b,hb,ne,freeB⟩
      by_cases right : i = b
      · subst b; exact ⟨hb,freeB,a,ha,ne.symm,freeA⟩
      exact False.elim (many ⟨a,ha,b,hb,ne,by simp [freeA,Ne.symm left],by simp [freeB,Ne.symm right]⟩)
    obtain ⟨hi,freeI,q,hq,ne,freeQ⟩ := pair
    refine ⟨i,hi,q,hq,ne,freeI,Or.inr ⟨by simp [Tree.path],?_⟩⟩
    intro a ha
    by_cases aq : a = q
    · simp [aq]
    by_cases ai : a = i
    · simp [ai,Tree.path]
    have mem : a ∈ Q := Decidable.byContradiction fun freeA =>
      many ⟨a,ha,q,hq,aq,by simp [freeA,ai],by simp [freeQ,ne.symm]⟩
    simp [mem]

theorem unchanged (same : Agree (t.path x) x y) : t.eval x = t.eval y := by
  induction t with
  | leaf => rfl
  | ask i next ih =>
    rw [Tree.path] at same
    rw [Tree.eval,Tree.eval,← same i List.mem_cons_self]
    exact ih _ (fun k hk => same k (List.mem_cons_of_mem i hk))

#print axioms reserve

end Transfers.ThirdPosition
