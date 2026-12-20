import TriJumpCost

/-!
# Placing companions in the prefix

Every companion outside E, and every shared companion small enough to
move, exchanges its entry with a spare member of E. We retain the
second-row witness and record any entry that is still shared.
-/

namespace Transfers.Triple.Jump

variable {m R t b d e : Nat} {c z w x y r : Row m} {u v : Int}
  {A E Y K C G D L M U W Q : List (Fin m)} {i j g f p a h : Fin m}

theorem switch (hz : Feasible c R z) (ah : a ≠ h)
    (afit : z h ≤ c a) (hfit : z a ≤ c h) :
    ∃ x, Feasible c R x ∧ x a = z h ∧ x h = z a ∧ ∀ k, k ≠ a → k ≠ h → x k = z k := by
  exact fill_pair (r := z) hz (show [a, h].Nodup by simp [ah]) (List.Perm.refl _)
    (fun _ _ => rfl) (by simp) afit hfit (by simp [Nat.add_comm])

/-- If a companion a is not exclusive to E there is a spare position
outside the two lists. -/
theorem spare (s : Setup c R d u v E p L) (la : A.length = 2) (ly : Y.length ≤ 3)
    (ha : a ∈ A) (bad : a ∉ rest E Y) : ∃ h ∈ rest E Y, h ∉ A := by
  have miss : ∀ k ∈ rest E Y, k ≠ a := fun _ hk eq => bad (eq ▸ hk)
  have size : 2 ≤ (rest E Y).length := by
    have sub : E ⊆ rest E Y ++ Y := by
      intro k hk
      by_cases ky : k ∈ Y <;> simp [hk, ky]
    have := s.nd.length_le_of_subset sub
    rw [List.length_append] at this
    have := s.five
    omega
  obtain ⟨h, hh, free⟩ := untouched (Q := A.erase a) (rest_nd s.nd Y)
    (by rw [List.length_erase_of_mem ha]; omega)
  exact ⟨h, hh, fun hit => free ((List.mem_erase_of_ne (miss h hh)).mpr hit)⟩

theorem relocate (s : Setup c R d u v E p L) (bd : Batch.Boundary p L i j)
    (hz : Feasible c R z) (jump : Cross c z 3 u i j A t) (guard : Guard c z v i j Y)
    (ha : a ∈ A) (hh : h ∈ rest E Y) (fresh : h ∉ A) (fit : z a ≤ c h) :
    ∃ x, Feasible c R x ∧ Cross c x 3 u i j (h :: A.erase a) t ∧
      Guard c x v i j Y ∧ x i = z i ∧ ∀ k ∈ A.erase a, x k = z k := by
  obtain ⟨he, hy⟩ := mem_rest.mp hh
  obtain ⟨mi, mj, _⟩ := s.jump bd
  have hi : h ≠ i := fun eq => mi (eq ▸ he)
  have hj : h ≠ j := fun eq => mj (eq ▸ he)
  have ai : a ≠ i := fun eq => jump.mi (eq ▸ ha)
  have aj : a ≠ j := fun eq => jump.mj (eq ▸ ha)
  have ah : a ≠ h := fun eq => fresh (eq ▸ ha)
  have small := jump.small h hi fresh
  have le := Nat.le_trans small (jump.high a ha)
  obtain ⟨x, hx, xa, xh, off⟩ := switch hz ah (Nat.le_trans le (hz.1 a)) fit
  have xi := off i ai.symm hi.symm
  have xj := off j aj.symm hj.symm
  have kept (k) (hk : k ∈ A.erase a) : x k = z k := by
    obtain ⟨ka, ka'⟩ := jump.nd.mem_erase_iff.mp hk
    exact off k ka (fun eq => fresh (eq ▸ ka'))
  have vals : ((h :: A.erase a).map x).Perm (A.map z) := by
    rw [List.map_cons, List.map_congr_left kept, xh]
    exact (List.perm_cons_erase ha).symm.map z
  have len := vals.length_eq
  rw [List.length_map, List.length_map] at len
  refine ⟨x, hx, ?_, guard.improve xj ?_, xi, kept⟩
  · refine ⟨List.nodup_cons.mpr ⟨fun e => fresh (List.mem_of_mem_erase e), jump.nd.erase a⟩,
      by rw [len]; exact jump.len, ?_, ?_, by rw [xj]; exact jump.pos, by rw [xi]; exact jump.room,
      by rw [xi, vals.sum_nat]; exact jump.cap, ?_, by rw [xi]; exact jump.low, ?_, ?_⟩
    · intro e
      exact (List.mem_cons.mp e).elim hi.symm (fun hit => jump.mi (List.mem_of_mem_erase hit))
    · intro e
      exact (List.mem_cons.mp e).elim hj.symm (fun hit => jump.mj (List.mem_of_mem_erase hit))
    · rw [List.map_cons, xi]
      exact (vals.cons _).mem_iff.mpr jump.att
    · intro k hk
      obtain ⟨b, hb, eq⟩ := List.mem_map.mp
        (vals.mem_iff.mp (List.mem_map_of_mem (f := x) hk))
      exact eq ▸ jump.high b hb
    · intro k ki out
      by_cases ka : k = a
      · rw [ka, xa]
        exact small
      rw [off k ka (fun e => out (List.mem_cons.mpr (.inl e)))]
      exact jump.small k ki fun hit => out
        (List.mem_cons_of_mem _ ((List.mem_erase_of_ne ka).mpr hit))
  · intro k hk
    by_cases ka : k = a
    · rw [ka, xa]
      exact le
    exact Nat.le_of_eq (off k ka (fun eq => hy (eq ▸ hk)))

private theorem smaller (nd : A.Nodup) (ha : a ∈ A) (bad : a ∉ U) (good : h ∈ U) (fresh : h ∉ A) :
    (rest (h :: A.erase a) U).length < (rest A U).length := by
  have sub : a :: rest (h :: A.erase a) U ⊆ rest A U := by
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact mem_rest.mpr ⟨ha, bad⟩
    obtain ⟨hit, miss⟩ := mem_rest.mp hk
    have ke := (List.mem_cons.mp hit).resolve_left (fun eq => miss (eq.symm ▸ good))
    exact mem_rest.mpr ⟨List.mem_of_mem_erase ke, miss⟩
  have ah : a ≠ h := fun eq => bad (eq.symm ▸ good)
  have na : a ∉ h :: A.erase a := fun e => (List.mem_cons.mp e).elim ah nd.not_mem_erase
  have old : (h :: A.erase a).Nodup :=
    List.nodup_cons.mpr ⟨fun e => fresh (List.mem_of_mem_erase e), nd.erase a⟩
  have clean := List.nodup_cons.mpr ⟨fun e => na (mem_rest.mp e).1, rest_nd old U⟩
  exact clean.length_le_of_subset sub

private theorem locate_aux (s : Setup c R d u v E p L) (bd : Batch.Boundary p L i j)
    (hz : Feasible c R z) (jump : Cross c z 3 u i j A t) (guard : Guard c z v i j Y)
    (n : Nat) (enough : (rest A (rest E Y)).length ≤ n) :
    ∃ x B, Feasible c R x ∧ Cross c x 3 u i j B t ∧ Guard c x v i j Y ∧ B ⊆ E ∧
      x i = z i ∧ ∀ k ∈ B, k ∈ Y → z i + 1 < x k ∧ k ∈ A ∧ x k = z k := by
  induction n generalizing z A with
  | zero =>
    have all (a) (ha : a ∈ A) : a ∈ E ∧ a ∉ Y := by
      apply mem_rest.mp
      apply Decidable.byContradiction
      intro miss
      have := List.length_pos_of_mem (mem_rest.mpr ⟨ha, miss⟩)
      omega
    exact ⟨z, A, hz, jump, guard, fun {_} ha => (all _ ha).1, rfl,
      fun k hk ky => False.elim ((all k hk).2 ky)⟩
  | succ n ih =>
    by_cases ready : ∀ a ∈ A, a ∈ E ∧ (a ∈ Y → z i + 1 < z a)
    · exact ⟨z, A, hz, jump, guard, fun {_} ha => (ready _ ha).1, rfl,
        fun k hk ky => ⟨(ready k hk).2 ky, hk, rfl⟩⟩
    obtain ⟨a, ha, trouble⟩ : ∃ a ∈ A, ¬(a ∈ E ∧ (a ∈ Y → z i + 1 < z a)) := by
      apply Classical.byContradiction
      intro none
      exact ready fun a ha => Classical.byContradiction fun no => none ⟨a, ha, no⟩
    have bad : a ∉ rest E Y := by
      intro hit
      obtain ⟨he, hy⟩ := mem_rest.mp hit
      exact trouble ⟨he, fun ky => False.elim (hy ky)⟩
    obtain ⟨h, hh, fresh⟩ := spare s (by have := jump.len; omega) guard.data.2.1 ha bad
    have lt := smaller jump.nd ha bad hh fresh
    have he := (mem_rest.mp hh).1
    have fit : z a ≤ c h := by
      by_cases ae : a ∈ E
      · have low : z a ≤ z i + 1 := Nat.le_of_not_gt (fun gt => trouble ⟨ae, fun _ => gt⟩)
        exact Nat.le_trans low (Nat.le_trans jump.room (s.dom h he i (s.jump bd).1))
      exact Nat.le_trans (hz.1 a) (s.dom h he a ae)
    obtain ⟨r, hr, jump', guard', ri, old⟩ := relocate s bd hz jump guard ha hh fresh fit
    obtain ⟨x, B, hx, cx, gx, be, xi, keep⟩ := ih hr jump' guard' (by omega)
    refine ⟨x, B, hx, cx, gx, be, xi.trans ri, ?_⟩
    intro k hk ky
    obtain ⟨large, hit, same⟩ := keep k hk ky
    have ke := (List.mem_cons.mp hit).resolve_left
      (fun eq => (mem_rest.mp hh).2 (eq ▸ ky))
    exact ⟨by omega, List.mem_of_mem_erase ke, same.trans (old k ke)⟩

theorem locate (s : Setup c R d u v E p L) (bd : Batch.Boundary p L i j)
    (hz : Feasible c R z) (jump : Cross c z 3 u i j A t) (guard : Guard c z v i j Y) :
    ∃ x B, Feasible c R x ∧ Cross c x 3 u i j B t ∧ Guard c x v i j Y ∧ B ⊆ E ∧
      x i = z i ∧ ∀ k ∈ B, k ∈ Y → z i + 1 < x k ∧ k ∈ A ∧ x k = z k :=
  locate_aux s bd hz jump guard _ (Nat.le_refl _)

#print axioms locate

end Transfers.Triple.Jump
