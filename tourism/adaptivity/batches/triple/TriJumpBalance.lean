import TriJumpLocate

/-!
# Raising the smaller companion

For the cost argument with fewer than three witness entries in E, a
large companion can be paired with a companion at the raised level.
The equal case transfers one unit, while the strict case exchanges the
recipient with the smaller companion.
-/

namespace Transfers.Triple.Jump

variable {m R t b d e : Nat} {c z w x y r : Row m} {u v : Int}
  {A E Y K C G D L M U W Q : List (Fin m)} {i j g f p a h : Fin m}

theorem swap_peak (hz : Feasible c R z) (jump : Cross c z 3 u i j A t)
    (ji : j ≠ i) (ha : a ∈ A) (fit : z i ≤ c a) (low : z a ≤ z i) :
    ∃ x, Feasible c R x ∧ Cross c x 3 u i j A t ∧ x i = z a ∧ x a = z i ∧
      ∀ k, k ≠ i → k ≠ a → x k = z k := by
  have ia : i ≠ a := fun eq => jump.mi (eq.symm ▸ ha)
  have ja : j ≠ a := fun eq => jump.mj (eq.symm ▸ ha)
  obtain ⟨x, hx, xi, xa, off⟩ := switch hz ia (Nat.le_trans low (hz.1 i)) fit
  have keep (k) (hk : k ∈ A.erase a) : x k = z k :=
    off k (fun e => jump.mi (e ▸ List.mem_of_mem_erase hk)) (jump.nd.mem_erase_iff.mp hk).1
  have room := jump.room
  refine ⟨x, hx, ⟨jump.nd, jump.len, jump.mi, jump.mj,
    by rw [off j ji ja]; exact jump.pos, by omega, ?_, ?_,
    by rw [xi]; exact jump.high _ ha, ?_, ?_⟩, xi, xa, off⟩
  · rw [Batch.list_mass x ha, List.map_congr_left keep]
    have cap := jump.cap
    rw [Batch.list_mass z ha] at cap
    omega
  · obtain ⟨k, hk, eq⟩ := List.mem_map.mp jump.att
    by_cases ki : k = i
    · exact List.mem_map.mpr ⟨a, List.mem_cons_of_mem _ ha, xa.trans (ki ▸ eq)⟩
    by_cases ka : k = a
    · exact List.mem_map.mpr ⟨i, List.mem_cons_self, xi.trans (ka ▸ eq)⟩
    exact List.mem_map.mpr ⟨k, hk, (off k ki ka).trans eq⟩
  · intro k hk
    by_cases ka : k = a
    · rw [ka, xa]
      exact jump.low
    rw [keep k ((List.mem_erase_of_ne ka).mpr hk)]
    exact jump.high _ hk
  · intro k ki miss
    rw [off k ki (fun e => miss (e.symm ▸ ha))]
    exact jump.small k ki miss

private theorem equal_case (hz : Feasible c R z) (jump : Cross c z 3 u i j A t)
    (guard : Guard c z v i j Y) (ha : a ∈ A) (hh : h ∈ A) (ab : a ≠ h)
    (large : z i + 1 < z a) (equal : z h = z i) (free : h ∉ Y)
    (room : z h + 1 ≤ c h) (cover : ∀ k ∈ A, k = a ∨ k = h) :
    ∃ x, Feasible c R x ∧ Cross c x 3 u i j A t ∧ Guard c x v i j Y ∧
      ∀ k ∈ A, x i + 1 ≤ x k := by
  obtain ⟨x, hx, tr⟩ := Batch.move_unit hz ab (by omega) room
  have xi := tr.off i (fun e => jump.mi (e.symm ▸ ha)) (fun e => jump.mi (e.symm ▸ hh))
  have xj := tr.off j (fun e => jump.mj (e.symm ▸ ha)) (fun e => jump.mj (e.symm ▸ hh))
  have := tr.loss
  have := tr.gain
  have low := jump.low
  have high (k) (hk : k ∈ A) : x i + 1 ≤ x k := by
    rcases cover k hk with rfl | rfl <;> omega
  have att : t = z i := by
    obtain ⟨k, hk, eq⟩ := List.mem_map.mp jump.att
    rcases List.mem_cons.mp hk with rfl | hit
    · exact eq.symm
    rcases cover k hit with rfl | rfl <;> omega
  refine ⟨x, hx, ?_, guard.improve xj.symm ?_, high⟩
  · refine ⟨jump.nd, jump.len, jump.mi, jump.mj, by rw [← xj]; exact jump.pos,
      by rw [← xi]; exact jump.room, ?_, ?_, by omega, ?_, ?_⟩
    · have delta := move_sum jump.nd tr
      rw [ite_eq_left ha, ite_eq_left hh] at delta
      have := jump.cap
      omega
    · exact List.mem_map.mpr ⟨i, List.mem_cons_self, by omega⟩
    · intro k hk
      have := high k hk
      omega
    · intro k ki miss
      rw [← tr.off k (fun e => miss (e.symm ▸ ha)) (fun e => miss (e.symm ▸ hh))]
      exact jump.small k ki miss
  · intro k hk
    by_cases ka : k = a
    · rw [ka]
      omega
    exact Nat.le_of_eq (tr.off k ka (fun e => free (e ▸ hk))).symm

def Balanced (z : Row m) (i : Fin m) (A : List (Fin m)) : Prop :=
  ∀ a ∈ A, z i + 1 < z a → ∀ k ∈ A, z i + 1 ≤ z k

theorem balance (s : Setup c R d u v E p L) (bd : Batch.Boundary p L i j)
    (hz : Feasible c R z) (jump : Cross c z 3 u i j A t) (guard : Guard c z v i j Y)
    (ae : A ⊆ E) (shared : ∀ a ∈ A, a ∈ Y → z i + 1 < z a) :
    ∃ x, Feasible c R x ∧ Cross c x 3 u i j A t ∧ Guard c x v i j Y ∧ Balanced x i A := by
  by_cases ready : Balanced z i A
  · exact ⟨z, hz, jump, guard, ready⟩
  obtain ⟨a, ha, large, h, hh, low⟩ :
      ∃ a ∈ A, z i + 1 < z a ∧ ∃ h ∈ A, z h ≤ z i := by
    apply Classical.byContradiction
    intro none
    exact ready fun a ha gt h hh => Nat.lt_of_not_ge (fun le => none ⟨a, ha, gt, h, hh, le⟩)
  have ah : a ≠ h := by intro eq; subst h; omega
  have perm : [a, h].Perm A := perm_subset (by simp [ah]) jump.nd
    (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> assumption)
    (by have := jump.len; simp; omega)
  have cover (k) (hk : k ∈ A) : k = a ∨ k = h := by simpa using perm.mem_iff.mpr hk
  have free : h ∉ Y := fun hit => Nat.not_lt_of_ge (by omega) (shared h hh hit)
  have room := Nat.le_trans jump.room (s.dom h (ae hh) i (s.jump bd).1)
  by_cases eq : z h = z i
  · obtain ⟨x, hx, jump', guard', high⟩ :=
      equal_case hz jump guard ha hh ah large eq free (by omega) cover
    exact ⟨x, hx, jump', guard', fun _ _ _ => high⟩
  obtain ⟨x, hx, jump', xi, xh, off⟩ := swap_peak hz jump (s.jump bd).2.2.symm hh (by omega) low
  have xj := off j (s.jump bd).2.2.symm (fun e => jump.mj (e.symm ▸ hh))
  refine ⟨x, hx, jump', guard.improve xj ?_, ?_⟩
  · intro k hk
    exact Nat.le_of_eq (off k (fun e => guard.data.2.2 (e ▸ hk)) (fun e => free (e ▸ hk)))
  · intro _ _ _ k hk
    have xa := off a (fun e => jump.mi (e ▸ ha)) ah
    rcases cover k hk with rfl | rfl <;> omega

#print axioms swap_peak
#print axioms balance

end Transfers.Triple.Jump
