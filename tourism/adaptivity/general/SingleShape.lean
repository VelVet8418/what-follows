import SinglePool

/-!
# Location of a first-row peak after replying

The queried values are split into two lists. One reproduces the movable
companions, the other consists of entries bounded by the separating level.
The two unqueried positions are called g and f.
-/

namespace Transfers.One

variable {m : Nat} {c z r x : Row m} {R h k d s b : Nat} {u v : Int}
variable {E A Y W K C B L D : List (Fin m)} {M : List Nat} {i j g f : Fin m}

theorem cut_from_perm (jump : Cross c z h u i j A s)
    (nd : (g :: D).Nodup) (perm : (D.map x).Perm (A.map z))
    (head : x g = z i + b) (low : ∀ t, t ∉ g :: D → x t ≤ s) :
    Cut x h s (u + b) (g :: D) := by
  refine ⟨nd, ?_, ?_, ?_, low⟩
  · have := perm.length_eq
    simp only [List.length_map] at this
    rw [List.length_cons, this, jump.len]
  · rw [List.map_cons, List.sum_cons, perm.sum_nat, head]
    have := jump.cap
    omega
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | td
    · have := jump.low
      omega
    · obtain ⟨a, ha, eq⟩ := List.mem_map.mp
        (perm.mem_iff.mp (List.mem_map_of_mem (f := x) td))
      rw [← eq]
      exact jump.high a ha

theorem Pool.clear (pool : Pool c z i j A Y K C B) (jump : Cross c z h u i j A s)
    (a : Fin m) (ha : a ∈ C) : a ∉ j :: B := by
  have inA := pool.split.mem_iff.mp (List.mem_append.mpr (.inr ha))
  exact fun e => (List.mem_cons.mp e).elim (fun eq => jump.mj (eq ▸ inA)) (pool.fixed a ha)

theorem pool_shape (st : Stage c z R h k d u v E i j A s)
    (pool : Pool c z i j A Y K C B)
    (perm : (g :: f :: L).Perm (j :: B))
    (vals : (L.map r).Perm (K.map z ++ M))
    (sm : ∀ n ∈ M, n ≤ s) (off : ∀ a, a ∉ j :: B → r a = z a) :
    ∃ D, (g :: D).Nodup ∧ C ⊆ D ∧
      (∀ a ∈ D, a ∈ j :: B ∨ a ∈ A) ∧
      ∀ x : Row m, x f ≤ s → (∀ a, a ≠ g → a ≠ f → x a = r a) →
        (D.map x).Perm (A.map z) ∧ ∀ a, a ∉ g :: D → x a ≤ s := by
  obtain ⟨P, T, split, saved, rest⟩ := split_values vals
  have nd := perm.nodup_iff.mpr (List.nodup_cons.mpr ⟨pool.miss, pool.nd⟩)
  simp only [List.nodup_cons, List.mem_cons, not_or] at nd
  have sub (a : Fin m) (ha : a ∈ P) : a ∈ L := split.subset (List.mem_append.mpr (.inl ha))
  have inside (a : Fin m) (ha : a ∈ P) : a ∈ j :: B :=
    perm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (sub a ha)))
  have nP := (List.nodup_append.mp (split.nodup_iff.mpr nd.2.2)).1
  have nC := (List.nodup_append.mp (pool.split.nodup_iff.mpr st.jump.nd)).2.1
  have clear (a : Fin m) (ha : a ∈ C) := pool.clear st.jump a ha
  have trim (a : Fin m) (ha : a ∈ C) : a ≠ g ∧ a ≠ f := by
    have h := clear a ha
    rw [← perm.mem_iff, List.mem_cons, List.mem_cons, not_or, not_or] at h
    exact ⟨h.1, h.2.1⟩
  refine ⟨P ++ C, ?_, (fun {a} ha => List.mem_append.mpr (.inr ha)), ?_, ?_⟩
  · apply List.nodup_cons.mpr
    constructor
    · intro e
      rcases List.mem_append.mp e with gp | gc
      · exact nd.1.2 (sub g gp)
      · exact (trim g gc).1 rfl
    · apply List.nodup_append.mpr
      refine ⟨nP, nC, ?_⟩
      intro a ap b bc eq
      subst b
      exact clear a bc (inside a ap)
  · intro a ha
    rcases List.mem_append.mp ha with ap | ac
    · exact .inl (inside a ap)
    · exact .inr (pool.split.mem_iff.mp (List.mem_append.mpr (.inr ac)))
  · intro x xf same
    have fixed (a : Fin m) (ha : a ∈ P) : x a = r a :=
      same a (fun eq => nd.1.2 (eq ▸ sub a ha)) (fun eq => nd.2.1 (eq ▸ sub a ha))
    have savedC (a : Fin m) (ha : a ∈ C) : x a = z a :=
      (same a (trim a ha).1 (trim a ha).2).trans (off a (clear a ha))
    constructor
    · rw [List.map_append, List.map_congr_left fixed, saved,
        List.map_congr_left savedC, ← List.map_append]
      exact pool.split.map z
    · intro a ha
      simp only [List.mem_cons, List.mem_append, not_or] at ha
      by_cases af : a = f
      · subst a
        exact xf
      rw [same a ha.1 af]
      by_cases al : a ∈ L
      · apply sm
        rw [← rest]
        exact List.mem_map_of_mem
          ((List.mem_append.mp (split.mem_iff.mpr al)).resolve_left ha.2.1)
      · have outside : a ∉ j :: B := by
          rw [← perm.mem_iff]
          simp [ha.1, af, al]
        have hole : a ∉ B := fun e => outside (List.mem_cons_of_mem _ e)
        rw [off a outside]
        apply st.jump.small a (fun eq => hole (eq.symm ▸ pool.inc))
        intro aa
        have ak := (List.mem_append.mp (pool.split.mem_iff.mpr aa)).resolve_right ha.2.2
        exact hole (pool.moving ak)

end Transfers.One
