import BKeyTiming

/-!
# The bound on the permitted first-row sum on a witness

First keep both members outside the active list and use two possible
splits. Then, if K is still too large, keep one zero outside and make
the other member part of the active list.
-/

namespace Transfers.Batch

variable {m : Nat} {c z : Row m} {R d A t : Nat} {u v : Int}
variable {E L : List (Fin m)} {a b h p w w' : Fin m} {held : Bool}
variable (s : Setup c R d u v E p L) (n : Normal c R u v E p L a b h A t)
include s n

namespace Key

theorem min_le_t : min (J R u) (K c v b h) ≤ t := by
  apply Nat.le_of_not_gt
  intro both
  let r := min (J R u) (min (K c v b h) (2 * t))
  have := n.pos
  have := n.bound s
  have := n.h_pos s
  have lo : t + 1 ≤ r := by unfold r; omega
  have hi : r ≤ K c v b h := by unfold r; omega
  obtain ⟨z, lay, zb, zh⟩ := n.toShape.layout s (B := t) (C := r - t)
    (n.j_eq s) n.v_lt (Nat.le_refl _) (by unfold r; omega) (by omega)
    (by unfold r; omega) (by unfold r; omega)
  obtain ⟨j, hj, room⟩ := lay.donor
  have miss : a ∉ rest E a b h := by simp [mem_rest s.nd]
  have sub : rest E a b h ⊆ E := fun _ hk => ((mem_rest s.nd).mp hk).1
  obtain ⟨_, play⟩ := start s n lay hj room (rest_nd s.nd a b h) sub miss
    (held := false) (w := p) (w' := p) (n.g_pos s) (by simp) (fun _ => rfl)
  let V := zone a j p (rest E a b h) A t
  have ma (large : t + 1 < A) : a ∉ V :=
    outside_zone s hj n.ha (fun sm => False.elim (Nat.not_le_of_gt large sm)) miss
  have mb : b ∉ V :=
    outside_zone s hj n.hb (fun _ => n.ab.symm) (by simp [mem_rest s.nd])
  have mh : h ∉ V :=
    outside_zone s hj n.hh (fun _ => n.ah.symm) (by simp [mem_rest s.nd])
  have cost := play_cost (extra := if A ≤ t + 1 then 1 else 2) s.ok play
    (fun _ _ ⟨_, e⟩ => e.extra_pair s n ma mb mh (by omega)
      (lay.small h (s.ep n.hh) n.ah.symm) (by omega) (by omega))
  have := n.len s
  by_cases sm : A ≤ t + 1 <;> simp [zone_length, sm] at cost <;> omega

/-- Enlarge the active list by h. It suffices to keep b small and ensure
    the second test in the selected passing completion. -/
theorem enlarged_bad (lay : Layout c R v p L a b h A t z)
    (mark : held = true → w ≠ w' ∧ w ∈ h :: rest E a b h ∧
      w' ∈ h :: rest E a b h ∧ z w = 0)
    (plain : held = false → w = w')
    (second : ∀ y, Feasible c R y → Above y u → y b = z b → y h ≤ t + 1 →
      (w = w' ∨ y w = 0 ∨ y w' = 0) → Pass c u v y) : False := by
  obtain ⟨j, hj, room⟩ := lay.donor
  let X := h :: rest E a b h
  let V := zone a j p X A t
  have nd : X.Nodup := List.nodup_cons.mpr ⟨by simp [mem_rest s.nd], rest_nd s.nd a b h⟩
  have sub : X ⊆ E := by
    intro k hk
    rcases List.mem_cons.mp hk with rfl | inside
    · exact n.hh
    · exact ((mem_rest s.nd).mp inside).1
  have miss : a ∉ X := by simp [X, n.ah, mem_rest s.nd]
  have size : 1 + due held 1 ≤ X.length := by
    have := n.g_pos s
    cases held <;> simp [X] <;> omega
  obtain ⟨_, play⟩ := start s n lay hj room nd sub miss size mark plain
  have ma (large : t + 1 < A) : a ∉ V :=
    outside_zone s hj n.ha (fun sm => False.elim (Nat.not_le_of_gt large sm)) miss
  have mb : b ∉ V :=
    outside_zone s hj n.hb (fun _ => n.ab.symm) (by simp [X, n.bh, mem_rest s.nd])
  have cost : V.length + (if A ≤ t + 1 then 0 else 1) ≤ d + 1 := by
    apply play_cost s.ok play
    rintro x y ⟨l, e⟩
    have yb := (e.off b mb).2
    have yh : y h ≤ t + 1 := by
      by_cases hl : h = l
      · have sm : A ≤ t + 1 := Nat.le_of_not_gt fun large =>
          n.ah (hl.trans (e.fixed large)).symm
        rw [hl, e.yl]
        exact sm
      · exact (e.small h hl).2
    exact e.extra s n (second y e.hy e.pass yb yh e.zero)
      (yb ▸ lay.small b (s.ep n.hb) n.ab.symm) ma mb
  have := n.len s
  by_cases sm : A ≤ t + 1 <;> simp [V, X, zone_length, sm] at cost <;> omega

end Key

theorem k_le_t : K c v b h ≤ t := by
  apply Nat.le_of_not_gt
  intro big
  have := Key.min_le_t s n
  have := n.h_pos s
  have fits : t ≤ (rest E a b h).length * t := by
    simpa using Nat.mul_le_mul_right t (n.g_pos s)
  obtain ⟨_, lay, zero, _⟩ := n.toShape.layout s (B := 0) (C := 0)
    (n.j_eq s) n.v_lt (by omega) (by omega) (by omega) (by omega) (by omega)
  apply Key.enlarged_bad s n lay (held := false) (w := p) (w' := p) (by simp) (fun _ => rfl)
  intro y hy up yb yh _
  exact Key.pair_test n hy up (by omega)

#print axioms Key.min_le_t
#print axioms k_le_t

end Transfers.Batch
