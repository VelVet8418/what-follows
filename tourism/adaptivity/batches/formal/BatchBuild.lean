import BatchFacts

/-!
# Realizing all feasible masses in a normal configuration

The first row has two distinguished entries. After prescribing both
entries on the second witness pair, put the remaining mass on the other
large columns and then on the tail, leaving one free unit there.
-/

namespace Transfers.Batch

variable {m : Nat} {c x y z w : Row m} {R d A t : Nat} {u v : Int}
variable {E L : List (Fin m)} {p i j a b h : Fin m}

variable {B C r : Nat} {g l : Row m}

theorem allocate_zeros (nd : L.Nodup) (hi : Row m) (n : Nat) (ub : n ≤ (L.map hi).sum) :
    ∃ x : Row m, (L.map x).sum = n ∧ (∀ k ∈ L, x k ≤ hi k) ∧
      ∀ k, k ∉ L → x k = 0 := by
  obtain ⟨x, eq, ok, off⟩ := allocate_bounded nd (fun _ => 0) (fun _ => 0) hi n
    (fun _ _ => Nat.zero_le _) (by simp [List.map_const', List.sum_replicate_nat]) ub
  exact ⟨x, eq, fun k hk => (ok k hk).2, off⟩

theorem allocate_flat (nd : L.Nodup) (ub : r ≤ L.length * t) :
    ∃ x : Row m, (L.map x).sum = r ∧ (∀ k ∈ L, x k ≤ t) ∧ ∀ k, k ∉ L → x k = 0 :=
  allocate_zeros nd (fun _ => t) r (by simpa [List.map_const', List.sum_replicate_nat] using ub)

theorem Setup.h_pos (s : Setup c R d u v E p L) (pos : 1 ≤ t) : 1 ≤ H c L t := by
  have val := cell_le_mass (fun i => min (c i) t) (List.getLast_mem s.tail)
  have := s.pos (L.getLast s.tail)
  unfold H
  omega

namespace Shape

variable (n : Shape c u E p a b h A t) (s : Setup c R d u v E p L)
include n s

/-- Combine prescribed values on the four distinguished columns with
    two independently assigned rows on G and L. -/
theorem assemble (fb : B ≤ t) (fh : C ≤ t)
    (fg : ∀ k ∈ rest E a b h, g k ≤ t)
    (fl : ∀ k ∈ L, l k ≤ min (c k) t)
    (sum : R = A + (t + 1) + (B + C) + ((rest E a b h).map g).sum + (L.map l).sum) :
    ∃ x : Row m, Feasible c R x ∧ x a = A ∧ x p = t + 1 ∧ x b = B ∧ x h = C ∧
      (∀ k, k ≠ p → k ≠ a → x k ≤ t) ∧
      (∀ k ∈ rest E a b h, x k = g k) ∧ (∀ k ∈ L, x k = l k) := by
  let x : Row m := fun k =>
    if k = a then A else if k = p then t + 1 else if k = b then B else
    if k = h then C else if k ∈ E then g k else l k
  have xa : x a = A := by simp [x]
  have xp : x p = t + 1 := by simp [x, (s.ep n.ha).symm]
  have xb : x b = B := by simp [x, n.ab.symm, s.ep n.hb]
  have xh : x h = C := by simp [x, n.ah.symm, s.ep n.hh, n.bh.symm]
  have xg (k) (hk : k ∈ rest E a b h) : x k = g k := by
    obtain ⟨he, ka, kb, kh⟩ := (mem_rest s.nd).mp hk
    simp [x, he, ka, kb, kh, s.ep he]
  have xl (k) (hk : k ∈ L) : x k = l k := by
    have ne (i) (hi : i ∈ E) : k ≠ i := fun e => s.outside hk (e ▸ hi)
    simp [x, ne a n.ha, ne b n.hb, ne h n.hh, s.lp hk, s.outside hk]
  have small (k) (kp : k ≠ p) (ka : k ≠ a) : x k ≤ t := by
    by_cases kb : k = b
    · rw [kb, xb]
      exact fb
    by_cases kh : k = h
    · rw [kh, xh]
      exact fh
    by_cases he : k ∈ E
    · have hk := (mem_rest s.nd).mpr ⟨he, ka, kb, kh⟩
      rw [xg k hk]
      exact fg k hk
    · have hk := (s.off he).resolve_left kp
      rw [xl k hk]
      exact Nat.le_trans (fl k hk) (Nat.min_le_right ..)
  refine ⟨x, ⟨?_, ?_⟩, xa, xp, xb, xh, small, xg, xl⟩
  · intro k
    by_cases ka : k = a
    · rw [ka, xa]
      exact n.fit
    rcases s.full k with he | rfl | hl
    · have := small k (s.ep he) ka
      have := s.high k he
      have := n.room
      omega
    · rw [xp]
      exact n.room
    · rw [xl k hl]
      exact Nat.le_trans (fl k hl) (Nat.min_le_left ..)
  · rw [n.total_eq s, xa, xp, xb, xh, List.map_congr_left xg, List.map_congr_left xl]
    exact sum.symm

/-- The given split B,C may be arbitrary as long as both values fit
    below t and the residual mass fits off the witness. -/
theorem layout (total : R = A + (t + 1) + J R u) (vc : v < (↑(c b + c h) : Int))
    (fb : B ≤ t) (fh : C ≤ t) (fk : B + C ≤ K c v b h) (fj : B + C ≤ J R u)
    (rem : J R u + 1 ≤ (rest E a b h).length * t + H c L t + (B + C)) :
    ∃ x, Layout c R v p L a b h A t x ∧ x b = B ∧ x h = C := by
  let M := (rest E a b h).length * t
  let N := J R u - (B + C)
  have hp := s.h_pos n.pos
  have lt : N - min N M < H c L t := by unfold N M; omega
  obtain ⟨g, gsum, fg, _⟩ := allocate_flat (t := t) (rest_nd s.nd a b h)
    (show min N M ≤ (rest E a b h).length * t from Nat.min_le_right ..)
  obtain ⟨l, lsum, fl, _⟩ := allocate_zeros s.ld (fun i => min (c i) t) _
    (Nat.le_of_lt lt)
  have sum : R = A + (t + 1) + (B + C) + ((rest E a b h).map g).sum + (L.map l).sum := by
    rw [gsum, lsum]
    unfold N
    omega
  obtain ⟨x, hx, xa, xp, xb, xh, small, _, xl⟩ := n.assemble s fb fh fg fl sum
  refine ⟨x, ⟨hx, xa, xp, small, ?_, ?_⟩, xb, xh⟩
  · apply (pair_pass_iff hx (k_exact vc)).mpr
    rw [xb, xh]
    exact fk
  · apply h_donor
    rw [List.map_congr_left xl, lsum]
    exact lt

/-- Sufficiency of the numerical conditions, allowing arbitrary signed caps. -/
theorem normal (total : R = A + (t + 1) + J R u) (vc : v < (↑(c b + c h) : Int))
    (rem : J R u + 1 ≤ (rest E a b h).length * t + H c L t + min (K c v b h) (2 * t)) :
    Normal c R u v E p L a b h A t := by
  have hp := s.h_pos n.pos
  let r := min (J R u) (min (K c v b h) (2 * t))
  obtain ⟨x, lx, _, _⟩ := n.layout s (B := min r t) (C := r - min r t) total vc
    (Nat.min_le_right ..) (by unfold r; omega) (by unfold r; omega)
    (by unfold r; omega) (by unfold r; omega)
  exact ⟨n, x, lx⟩

end Shape

theorem normal_iff (s : Setup c R d u v E p L) (sh : Shape c u E p a b h A t) :
    Normal c R u v E p L a b h A t ↔
      R = A + (t + 1) + J R u ∧ v < (↑(c b + c h) : Int) ∧
      J R u + 1 ≤ (rest E a b h).length * t + H c L t + min (K c v b h) (2 * t) :=
  ⟨fun n => ⟨n.j_eq s, n.v_lt, n.bound s⟩, fun ⟨j, v, rem⟩ => sh.normal s j v rem⟩

#print axioms Shape.assemble
#print axioms Shape.layout
#print axioms normal_iff

end Transfers.Batch
