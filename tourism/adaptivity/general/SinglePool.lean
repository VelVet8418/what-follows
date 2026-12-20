import SingleBase

/-!
# Moving the companion positions

K consists of companions allowed to move. C contains the rest. A terminal
pair uses two previously unasked places g and f. The old companions in
K are represented by queried places with the same first-row values.
-/

namespace Transfers.One

variable {m : Nat}

structure Choice (z : Row m) (i : Fin m) (A U K C : List (Fin m)) : Prop where
  split : (K ++ C).Perm A
  sub : K ⊆ U
  bound : ∀ a ∈ K, z a ≤ z i + 1

structure Pool (c z : Row m) (i j : Fin m) (A Y K C B : List (Fin m)) : Prop where
  nd : B.Nodup
  inc : i ∈ B
  miss : j ∉ B
  room : ∀ t ∈ B, c i ≤ c t
  avoid : ∀ t ∈ Y, t ≠ i → t ∉ B
  fixed : ∀ t ∈ C, t ∉ B
  moving : K ⊆ B
  split : (K ++ C).Perm A
  bound : ∀ a ∈ K, z a ≤ z i + 1

variable {c z w x y : Row m} {R h k d s : Nat} {u v : Int}
variable {E A Y Z G U W K C B : List (Fin m)} {i j g : Fin m}

/-- The pool is the old recipient, the movable companions and G. -/
theorem prepare (st : Stage c z R h k d u v E i j A s)
    (prior : Prior c z w k v E A i j Y Z) (parts : Parts E A Y G U W)
    (ch : Choice z i A U K C) : Pool c z i j A Y K C (i :: (K ++ G)) := by
  have split := ch.split.nodup_iff.mpr st.jump.nd
  obtain ⟨nk, _, dis⟩ := List.nodup_append.mp split
  have up (a : Fin m) (ha : a ∈ K) := (parts.u a).mp (ch.sub ha)
  have sub (a : Fin m) (ha : a ∈ K ++ G) : a ∈ E ∧ a ∉ Y := by
    rcases List.mem_append.mp ha with ak | ag
    · exact ⟨(up a ak).1, (up a ak).2.2⟩
    · obtain ⟨he, _, hy⟩ := (parts.g a).mp ag
      exact ⟨he, hy⟩
  have out : ∀ t, t ∉ E → t ∉ K ++ G := fun t he ht => he (sub t ht).1
  refine ⟨?_, List.mem_cons_self, ?_, ?_, ?_, ?_,
    (fun {a} ha => List.mem_cons_of_mem _ (List.mem_append.mpr (.inl ha))), ch.split, ch.bound⟩
  · apply List.nodup_cons.mpr
    refine ⟨out i st.frame.mi, List.nodup_append.mpr ⟨nk, parts.ng, ?_⟩⟩
    intro a ha b hb eq
    subst b
    exact ((parts.g a).mp hb).2.1 (up a ha).2.1
  · exact fun e => (List.mem_cons.mp e).elim st.frame.ij.symm (out j st.frame.mj)
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | mem
    · exact Nat.le_refl _
    · exact (st.frame.dom t (sub t mem).1).1
  · intro t ty ti inside
    exact (sub t ((List.mem_cons.mp inside).resolve_left ti)).2 ty
  · intro t tc inside
    have ta := ch.split.mem_iff.mp (List.mem_append.mpr (.inr tc))
    rcases List.mem_cons.mp inside with eq | mem
    · exact st.jump.mi (eq ▸ ta)
    rcases List.mem_append.mp mem with tk | tg
    · exact dis t tk t tc rfl
    · exact ((parts.g t).mp tg).2.1 ta

/-- When a second-row witness uses i, carry that role to g. The remaining
    witness entries only need to be at least their original values. -/
theorem relocate (nd : Y.Nodup) (len : Y.length = k)
    (above : v < (↑(Y.map x).sum : Int)) (sub : W ⊆ Y) (miss : i ∉ W)
    (spare : ∀ t ∈ Y, t ≠ i → t ≠ g)
    (move : x i ≤ y g) (rest : ∀ t ∈ Y, t ≠ i → x t ≤ y t) :
    Supports y k v W := by
  by_cases hi : i ∈ Y
  · have away : g ∉ Y.erase i := by
      intro hg
      obtain ⟨gi, gy⟩ := nd.mem_erase_iff.mp hg
      exact spare g gy gi rfl
    refine ⟨g :: Y.erase i, List.nodup_cons.mpr ⟨away, nd.erase _⟩, ?_, ?_, ?_⟩
    · have := List.length_pos_of_mem hi
      rw [List.length_cons, List.length_erase_of_mem hi]
      omega
    · intro t ht
      exact List.mem_cons_of_mem _ (nd.mem_erase_iff.mpr
        ⟨fun eq => miss (eq ▸ ht), sub ht⟩)
    · have rem : ∀ t ∈ Y.erase i, x t ≤ y t := by
        intro t ht
        obtain ⟨ti, ty⟩ := nd.mem_erase_iff.mp ht
        exact rest t ty ti
      have := mass_sum_le rem
      rw [((List.perm_cons_erase hi).map x).sum_nat, List.map_cons, List.sum_cons] at above
      rw [List.map_cons, List.sum_cons]
      omega
  · refine ⟨Y, nd, len, sub, ?_⟩
    have := mass_sum_le (U := Y) (x := x) (y := y)
      fun t ht => rest t ht (fun eq => hi (eq ▸ ht))
    omega

end Transfers.One
