import DimJointPair

/-!
# Preparing a plan before the last two questions

This restates the assembly in JointRich with the plan exposed. The spare
move is selected after seeing which of the two final places was asked.
-/

namespace Transfers.Dimension

open Joint

variable {m : Nat} {c z : Row m} {R h k s t : Nat} {u v : Int}
  {A H E G U W K F : List (Fin m)} {i j : Fin m}

private theorem orient_pair {B : List (Fin m)} {n : Nat}
    (room : n ≤ c i)
    (big : ∀ a ∈ B, a ≠ i → a ≠ j → n ≤ c a ∧ c j ≤ c a) :
    ∀ p ∈ B, ∀ q ∈ B, p ≠ q →
      (n ≤ c p ∧ c j ≤ c q) ∨ (n ≤ c q ∧ c j ≤ c p) := by
  have first (a) (ha : a ∈ B) (ne : a ≠ j) : n ≤ c a := by
    by_cases ai : a = i
    · rw [ai]
      exact room
    · exact (big a ha ai ne).1
  have last (a) (ha : a ∈ B) (ne : a ≠ i) : c j ≤ c a := by
    by_cases aj : a = j
    · rw [aj]
      exact Nat.le_refl _
    · exact (big a ha ne aj).2
  intro p hp q hq pq
  by_cases pj : p = j
  · subst p
    exact .inr ⟨first q hq pq.symm, Nat.le_refl _⟩
  by_cases qi : q = i
  · subst q
    exact .inr ⟨room, last p hp pq⟩
  exact .inl ⟨first p hp pj, last q hq qi⟩

/-- A transferable block K of companions, with F the fixed remainder.
The statement also applies after altering the two original endpoints. -/
theorem prepare_plan
    (hz : Feasible c R z)
    (jump : Cross c z h u i j A s) (second : Cross c (other c z) k v j i H t)
    (ij : i ≠ j) (ng : G.Nodup)
    (g : ∀ a ∈ G, a ≠ i ∧ a ≠ j ∧ a ∉ A ∧ a ∉ H ∧ z i + 1 ≤ c a ∧ c j ≤ c a)
    (split : (K ++ F).Perm A)
    (move : ∀ a ∈ K, a ∉ H ∧ z i + 1 ≤ c a ∧ c j ≤ c a ∧ z a = s)
    (fit : s ≤ c j) :
    Plan c z R h k u v F H (i :: j :: (K ++ G)) (K.map z) (G.map z) s (z i) (z j) (c j) 0 ∧
    (∀ a ∈ i :: j :: (K ++ G), a ≠ i → a ≠ j → z i + 1 ≤ c a ∧ c j ≤ c a) := by
  have extra : Extra c z F H s 0 := .inr (fun _ short => False.elim (Nat.not_lt_zero _ short))
  let B := i :: j :: (K ++ G)
  have subK : K ⊆ A := fun {_} ha => split.mem_iff.mp (List.mem_append.mpr (.inl ha))
  have subF : F ⊆ A := fun {_} ha => split.mem_iff.mp (List.mem_append.mpr (.inr ha))
  obtain ⟨nk, nf, dis⟩ := List.nodup_append.mp (split.nodup_iff.mpr jump.nd)
  have clear (a) (ha : a ∈ A) : a ≠ i ∧ a ≠ j ∧ a ∉ G :=
    ⟨fun e => jump.mi (e ▸ ha), fun e => jump.mj (e ▸ ha), fun e => (g a e).2.2.1 ha⟩
  have nd : B.Nodup := by
    have ig : i ∉ G := fun e => (g i e).1 rfl
    have jg : j ∉ G := fun e => (g j e).2.1 rfl
    have ik : i ∉ K := fun e => jump.mi (subK e)
    have jk : j ∉ K := fun e => jump.mj (subK e)
    refine List.nodup_cons.mpr ⟨by simp [ij, ik, ig], List.nodup_cons.mpr
      ⟨by simp [jk, jg], List.nodup_append.mpr ⟨nk, ng, ?_⟩⟩⟩
    exact fun a ha w hw aw => (clear a (subK ha)).2.2 (aw ▸ hw)
  have fixed : ∀ a ∈ F, a ∉ B := by
    intro a ha
    obtain ⟨ai, aj, ag⟩ := clear a (subF ha)
    have ak : a ∉ K := fun e => dis a e a ha rfl
    simp [B, ai, aj, ak, ag]
  have fixed' : ∀ a ∈ H, a ∉ B := by
    intro a ha
    have ai : a ≠ i := fun e => second.mj (e ▸ ha)
    have aj : a ≠ j := fun e => second.mi (e ▸ ha)
    have ak : a ∉ K := fun e => (move a e).1 ha
    have ag : a ∉ G := fun e => (g a e).2.2.2.1 ha
    simp [B, ai, aj, ak, ag]
  have big : ∀ a ∈ B, a ≠ i → a ≠ j → z i + 1 ≤ c a ∧ c j ≤ c a := by
    intro a ha ai aj
    simp only [B, List.mem_cons, ai, aj, false_or, List.mem_append] at ha
    rcases ha with ha | ha
    · exact ⟨(move a ha).2.1, (move a ha).2.2.1⟩
    · exact (g a ha).2.2.2.2
  have enough (a) (ha : a ∈ B) : s ≤ c a := by
    by_cases aj : a = j
    · rw [aj]
      exact fit
    have room : z i + 1 ≤ c a := by
      by_cases ai : a = i
      · rw [ai]
        exact jump.room
      · exact (big a ha ai aj).1
    exact Nat.le_trans (Nat.le_succ_of_le jump.low) room
  have plan : Plan c z R h k u v F H B (K.map z) (G.map z) s (z i) (z j) (c j) 0 := by
    refine ⟨hz, nd, nf, second.nd, fixed, fixed', ?_, ?_, second.len, ?_, ?_, ?_,
      jump.pos, jump.small j ij.symm jump.mj, jump.low,
      fun a ha => jump.high a (subF ha), ?_, ?_, ?_, enough, orient_pair jump.room big, extra⟩
    · simp [B]
    · rw [List.length_map, ← List.length_append, split.length_eq]
      exact jump.len
    · simp [B, Nat.add_assoc]
    · have eq := (split.map z).sum_nat
      rw [List.map_append, List.sum_append] at eq
      rw [eq]
      exact jump.cap
    · exact Int.le_of_eq second.cap.symm
    · intro a af ab
      have ai : a ≠ i := fun e => ab (by simp [B, e])
      apply jump.small a ai
      intro aa
      have ak := (List.mem_append.mp (split.mem_iff.mpr aa)).resolve_right af
      exact ab (by simp [B, ak])
    · intro n hn
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hn
      exact (move a ha).2.2.2
    · intro n hn
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hn
      exact jump.small a (g a ha).1 (g a ha).2.2.1
  exact ⟨plan,big⟩

end Transfers.Dimension
