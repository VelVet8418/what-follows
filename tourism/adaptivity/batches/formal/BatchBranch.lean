import BatchOrigin

/-!
# A single query on a branch containing a boundary transfer

All feasible rows on that branch have the same test on column p,
with the threshold fixed by the original transfer.
-/

namespace Transfers.Batch

variable {m : Nat} {c x y z w : Row m} {R d A t : Nat} {u v : Int}
variable {E L : List (Fin m)} {p i j a b h : Fin m}

variable {g : Fin m}

/-- If the mass is concentrated in one column except for at most one
    unit, a pair witnesses the whole mass. -/
private theorem pair_whole (hx : Feasible c R x) (pb : p ≠ b)
    (small : R ≤ x p + 1) (cap : u < (R : Int)) : Above x u := by
  by_cases some : ∃ k, k ≠ p ∧ 0 < x k
  · obtain ⟨k, kp, pos⟩ := some
    exact ⟨p, k, kp.symm, by omega⟩
  · have off (k) (hk : k ∉ [p]) : x k = 0 :=
      Nat.eq_zero_of_not_pos fun h => some ⟨k, by simpa using hk, h⟩
    have eq := total_supported (by simp : [p].Nodup) off
    rw [hx.2] at eq
    simp at eq
    exact ⟨p, b, pb, by omega⟩

namespace Origin

variable (o : Origin c R u v E p L b h z j a g)
  (s : Setup c R d u v E p L) (laws : Laws c R u v E p L)
include o s laws

/-- Both witness entries are bounded by their combined allowance. Tail
    entries are bounded by capacity, and remaining entries were read. -/
private theorem small (hx : Feasible c R x) (same : Agree (E.erase b) x z)
    (pair : x b + x h ≤ K c v b h) (k : Fin m) (kp : k ≠ p) (ka : k ≠ a) :
    x k ≤ min (z a) (z p) := by
  by_cases he : k ∈ E
  · by_cases kb : k = b
    · subst k
      have := laws.k_le_t o.normal
      omega
    · rw [same k (s.nd.mem_erase_iff.mpr ⟨kb, he⟩)]
      have := o.jump.small k kp ka
      omega
  have hk := (s.off he).resolve_left kp
  exact Nat.le_trans (hx.1 k) (laws.tail o.normal k hk)

private theorem fixed (ha : a ∈ E) (ab : a ≠ b) (ah : a ≠ h)
    (hx : Feasible c R x) (same : Agree (E.erase b) x z) :
    Pass c u v x ↔ z p + 1 ≤ x p := by
  have xa := same a (s.nd.mem_erase_iff.mpr ⟨ab, ha⟩)
  have cap := o.jump.cap
  have ap := o.jump.ai
  constructor
  · intro pass
    have pair := o.needed_fixed s laws ha ab ah hx xa pass.2
    have low := o.small s laws hx same pair
    apply Nat.le_of_not_gt
    intro lt
    by_cases order : z a ≤ z p
    · apply capped_one (x := x) (i := p) (Int.le_of_eq cap) order (by omega) _ pass.1
      intro k kp
      by_cases ka : k = a
      · rw [ka, xa]
        exact Nat.le_refl _
      have := low k kp ka
      omega
    · apply capped_one (x := x) (i := a) (A := z a) (t := z p) (by omega)
        (by omega) (by omega) _ pass.1
      intro k ka
      by_cases kp : k = p
      · rw [kp]
        omega
      have := low k kp ka
      omega
  · intro ge
    refine ⟨⟨p, a, ap.symm, by omega⟩, b, h, o.normal.bh,
      (pair_pass_iff hx o.normal.k_eq).mpr ?_⟩
    have nd : [a, p, b, h].Nodup := by
      simp [ap, ab, ah, (s.ep o.normal.hb).symm, (s.ep o.normal.hh).symm, o.normal.bh]
    have eq := subtotal_le nd x
    rw [hx.2] at eq
    simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at eq
    have := o.total_eq s
    have := laws.j_le_k o.normal
    omega

private theorem moved (out : a = b ∨ a = h ∨ a ∈ L)
    (hx : Feasible c R x) (same : Agree (E.erase b) x z) :
    Pass c u v x ↔ z p + 1 ≤ x p := by
  have lo := laws.k_le_t o.normal
  have mass := o.witness
  have le : z a ≤ min (z a) (z p) ∧
      (K c v b h = min (z a) (z p) ∨ ∃ k ∈ L, min (z a) (z p) ≤ c k) := by
    rcases out with rfl | rfl | hl
    · exact ⟨by omega, .inl (by omega)⟩
    · exact ⟨by omega, .inl (by omega)⟩
    · have := laws.tail o.normal a hl
      have := o.jump.hz.1 a
      exact ⟨by omega, .inr ⟨a, hl, by omega⟩⟩
  have room := o.jump.room
  have large : max (z a) (z p) + 1 ≤ c p := by omega
  have need := laws.toBounds.necessary s o.normal (by omega)
  obtain ⟨one, zero, full⟩ := exceptional_parameters s laws.toBounds o.normal need large le.2
  have lowA := le.1
  clear le
  have cap := o.jump.cap
  have pos : 1 ≤ z p := by omega
  constructor
  · intro pass
    have pair := need x hx pass.2
    have low := o.small s laws hx same pair
    apply Nat.le_of_not_gt
    intro lt
    apply capped_one (x := x) (i := p) (A := z p) (t := 1) (by omega) pos
      (by omega) _ pass.1
    intro k kp
    by_cases ka : k = a
    · subst k
      rcases out with rfl | rfl | hl
      · omega
      · omega
      · have := laws.tail o.normal a hl
        have := hx.1 a
        omega
    have := low k kp ka
    omega
  · intro ge
    have pb := (s.ep o.normal.hb).symm
    have ph := (s.ep o.normal.hh).symm
    have := o.total_eq s
    refine ⟨pair_whole hx pb (by omega) (by omega), b, h, o.normal.bh,
      (pair_pass_iff hx o.normal.k_eq).mpr ?_⟩
    have eq := subtotal_le (by simp [pb, ph, o.normal.bh] : [p,b,h].Nodup) x
    rw [hx.2] at eq
    simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at eq
    omega

theorem decision (hx : Feasible c R x) (same : Agree (E.erase b) x z) :
    vote c u v x = true ↔ z p + 1 ≤ x p := by
  rw [vote_true]
  by_cases out : a = b ∨ a = h ∨ a ∈ L
  · exact o.moved s laws out hx same
  have ha : a ∈ E := by
    apply Decidable.byContradiction
    intro miss
    exact out (.inr (.inr ((s.off miss).resolve_left o.jump.ai)))
  exact o.fixed s laws ha (fun eq => out (.inl eq)) (fun eq => out (.inr (.inl eq))) hx same

end Origin

#print axioms Origin.decision

end Transfers.Batch
