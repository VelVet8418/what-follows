import TriGame

/-!
# Choosing the last reply before two positions remain

On the last question, the two compatible completions may be chosen before
giving the answer. Their agreement with all earlier observations is enough.
-/

namespace Transfers.Triple

variable {m R d n : Nat} {c x y z w r : Row m} {f : Row m → Bool}
  {U V B C P Q : List (Fin m)} {i j : Fin m} {H : List (Fin m) → Row m → Prop}

variable {G : Row m → Row m → Prop}

def LastThree (V : List (Fin m)) (z : Row m) (H : List (Fin m) → Row m → Prop)
    (G : Row m → Row m → Prop) : Prop :=
  ∀ Q r, Q.Nodup → H Q r → ∀ i a b, (i :: a :: b :: Q).Perm V →
    ∃ x y, G x y ∧ Agree Q x r ∧ Agree Q y r ∧ x i = y i ∧
      ∀ k, k ∉ V → x k = z k ∧ y k = z k

private theorem reaching {U Q : List (Fin m)} {x r : Row m} (step : Extends H) (finish : LastThree V z H G)
    (nd : V.Nodup) (size : 3 ≤ U.length) (perm : (U ++ Q).Perm V)
    (hist : H Q x) (asked : Agree Q r x)
    (away : ∀ i, i ∉ V → r i = z i) : Plays U r G := by
  have clean := perm.symm.nodup nd
  obtain ⟨un,qn,_⟩ := List.nodup_append.mp clean
  have ne : U ≠ [] := by intro e; simp [e] at size
  have next (i) (hi : i ∈ U) : ∃ a, Plays (U.erase i) (answerAt r i a) G := by
    have fresh := apart clean hi
    have loc : (U.erase i ++ i :: Q).Perm V :=
      List.perm_middle.trans (((List.perm_cons_erase hi).symm.append_right Q).trans perm)
    by_cases right : 3 ≤ (U.erase i).length
    · obtain ⟨w,h,e⟩ := step qn hist i fresh
      refine ⟨w i,reaching step finish nd right loc h ?_ ?_⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hq
        · simp [answerAt]
        have ji : j ≠ i := fun eq => fresh (eq ▸ hq)
        rw [answerAt,ite_eq_right ji,asked j hq,e j hq]
      · intro j hj
        have ji : j ≠ i := fun eq => hj (eq ▸ perm.subset (List.mem_append_left _ hi))
        rw [answerAt,ite_eq_right ji,away j hj]
    have len : (U.erase i).length = 2 := by
      rw [List.length_erase_of_mem hi] at right ⊢
      omega
    obtain ⟨a,T,split⟩ := List.exists_cons_of_ne_nil
      (show U.erase i ≠ [] by intro e; simp [e] at len)
    rw [split, List.length_cons] at len
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (show T.length = 1 by omega)
    rw [split] at loc ⊢
    have full : (i :: a :: b :: Q).Perm V := List.perm_middle.symm.trans loc
    obtain ⟨y,w,goal,ya,wa,same,off⟩ := finish Q x qn hist i a b full
    refine ⟨y i, .last ⟨y,w,goal,?_⟩⟩
    intro j ja jb
    by_cases ji : j = i
    · subst j
      simp [answerAt,same]
    rw [answerAt,ite_eq_right ji]
    by_cases inV : j ∈ V
    · have jq : j ∈ Q := by simpa [ji,ja,jb] using full.mem_iff.mpr inV
      rw [ya j jq,wa j jq,asked j jq]
      exact ⟨rfl,rfl⟩
    · rw [away j inV]
      exact off j inV
  let ans (i : Fin m) := if hi : i ∈ U then Classical.choose (next i hi) else 0
  refine .step un ne ans ?_
  intro i hi
  simpa only [ans, dite_eq_left hi] using Classical.choose_spec (next i hi)
termination_by U.length
decreasing_by rw [List.length_erase_of_mem hi]; omega

theorem play_last (step : Extends H) (init : H [] x) (finish : LastThree V z H G)
    (nd : V.Nodup) (size : 3 ≤ V.length) : Plays V z G :=
  reaching step finish nd size (by simp) init (by simp [Agree]) (fun _ _ => rfl)

#print axioms play_last

end Transfers.Triple
