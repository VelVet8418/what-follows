import TriGame

/-!
# Assigning values in order of first observations

The hidden positions C may be permuted at each query. The answers at P
already observed in the block keep their positions in the value list.
-/

namespace Transfers.Triple

variable {m R d n : Nat} {c x y z w r : Row m} {f : Row m → Bool}
  {U V B C P Q : List (Fin m)} {i j : Fin m} {H : List (Fin m) → Row m → Prop}

variable {S T : List Nat}

theorem assign (B : List (Fin m)) (S : List Nat) (nd : B.Nodup) (len : B.length = S.length)
    (z : Row m) : ∃ r : Row m, B.map r = S ∧ ∀ k, k ∉ B → r k = z k := by
  induction B generalizing S with
  | nil =>
    have e : S = [] := List.eq_nil_of_length_eq_zero len.symm
    exact ⟨z, e.symm, fun _ _ => rfl⟩
  | cons i B ih =>
    obtain ⟨a, S, rfl⟩ := List.exists_cons_of_ne_nil
      (show S ≠ [] by intro e; simp [e] at len)
    obtain ⟨miss, tail⟩ := List.nodup_cons.mp nd
    obtain ⟨r, vals, off⟩ := ih S tail (by simpa using len)
    refine ⟨answerAt r i a, ?_, ?_⟩
    · have eq : B.map (answerAt r i a) = B.map r := by
        apply List.map_congr_left
        intro k hk
        have ne : k ≠ i := fun e => miss (e ▸ hk)
        simp [answerAt, ne]
      rw [List.map_cons, eq, vals]
      simp [answerAt]
    · intro k hk
      simp at hk
      simp [answerAt, hk.1, off k hk.2]

structure Trace (Q B P C : List (Fin m)) : Prop where
  perm : (P ++ C).Perm B
  asked : P ⊆ Q
  free : ∀ k ∈ C, k ∉ Q

namespace Trace
variable (h : Trace Q B P C)
include h

theorem known (hi : i ∈ Q) (hb : i ∈ B) : i ∈ P :=
  (List.mem_append.mp (h.perm.mem_iff.mpr hb)).resolve_right (fun e => h.free i e hi)

theorem inside (hi : i ∈ P) : i ∈ B := h.perm.subset (List.mem_append_left _ hi)
theorem hidden (hi : i ∈ C) : i ∈ B := h.perm.subset (List.mem_append_right _ hi)
theorem length : P.length + C.length = B.length := by
  simpa only [List.length_append] using h.perm.length_eq

theorem more (nd : B.Nodup) (fresh : i ∉ Q) (hb : i ∈ B) :
    Trace (i :: Q) B (P ++ [i]) (C.erase i) := by
  have hc := (List.mem_append.mp (h.perm.mem_iff.mpr hb)).resolve_left
    (fun e => fresh (h.asked e))
  refine ⟨?_, ?_, ?_⟩
  · rw [List.append_assoc]
    exact ((List.perm_cons_erase hc).symm.append_left P).trans h.perm
  · intro j hj
    rcases List.mem_append.mp hj with hj | hj
    · exact List.mem_cons_of_mem _ (h.asked hj)
    · exact List.mem_cons.mpr (.inl (List.mem_singleton.mp hj))
  · intro j hj inQ
    rcases List.mem_cons.mp inQ with rfl | hq
    · exact (List.nodup_append.mp (h.perm.symm.nodup nd)).2.1.not_mem_erase hj
    exact h.free j (List.mem_of_mem_erase hj) hq

theorem skip (hb : i ∉ B) : Trace (i :: Q) B P C := by
  refine ⟨h.perm, fun _ hj => List.mem_cons_of_mem _ (h.asked hj), ?_⟩
  intro j hj mem
  rcases List.mem_cons.mp mem with rfl | hq
  · exact hb (h.hidden hj)
  · exact h.free j hj hq

end Trace

theorem same_past {D : List (Fin m)} (first : (P ++ C).map x = S)
    (second : (P ++ D).map y = T) (eq : S.take P.length = T.take P.length) :
    Agree P x y := by
  rw [← first, ← second, ← List.map_take, ← List.map_take, List.take_left, List.take_left] at eq
  exact List.map_eq_map_iff.mp eq

def Replay (B : List (Fin m)) (S : List Nat) (z : Row m) (Q : List (Fin m)) (r : Row m) :
    Prop :=
  ∃ P C, Trace Q B P C ∧ (P ++ C).map r = S ∧ ∀ k, k ∉ B → r k = z k

theorem replay_start (z : Row m) (nd : B.Nodup) (len : B.length = S.length) :
    ∃ r, Replay B S z [] r := by
  obtain ⟨r,vals,off⟩ := assign B S nd len z
  exact ⟨r, [], B, ⟨.refl _, by simp, by simp⟩, vals, off⟩

theorem replay_step (nd : B.Nodup) : Extends (Replay B S z) := by
  rintro Q r _ ⟨P,C,h,vals,off⟩ i fresh
  by_cases inside : i ∈ B
  · have next := h.more nd fresh inside
    have len := next.perm.length_eq.trans (h.perm.length_eq.symm.trans
      ((List.length_map r).symm.trans (congrArg List.length vals)))
    obtain ⟨w, order, away⟩ := assign _ _ (next.perm.symm.nodup nd) len z
    have outside (j) (hj : j ∉ B) : w j = z j :=
      away j (fun e => hj (next.perm.subset e))
    refine ⟨w, ⟨_,_,next,order,outside⟩, ?_⟩
    rw [List.append_assoc] at order
    have same := same_past vals order rfl
    intro j hj
    by_cases jb : j ∈ B
    · exact same j (h.known hj jb)
    · exact (off j jb).trans (outside j jb).symm
  exact ⟨r, ⟨_,_,h.skip inside,vals,off⟩, fun _ _ => rfl⟩

def Overlay (B : List (Fin m)) (H₁ H₂ : List (Fin m) → Row m → Prop)
    (Q : List (Fin m)) (x : Row m) : Prop :=
  ∃ a b, H₁ Q a ∧ H₂ Q b ∧ x = mix B b a

theorem Extends.overlay {H₁ H₂ : List (Fin m) → Row m → Prop} (B : List (Fin m))
    (left : Extends H₁) (right : Extends H₂) : Extends (Overlay B H₁ H₂) := by
  rintro Q _ nd ⟨a,b,ha,hb,rfl⟩ i fresh
  obtain ⟨u,hu,au⟩ := left nd ha i fresh
  obtain ⟨v,hv,bv⟩ := right nd hb i fresh
  refine ⟨_, ⟨u,v,hu,hv,rfl⟩, ?_⟩
  intro j hj
  simp [mix, au j hj, bv j hj]

#print axioms replay_step

end Transfers.Triple
