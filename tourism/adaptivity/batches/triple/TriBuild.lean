import TriFacts

/-!
# Every feasible residual mass can be allocated
-/

namespace Transfers.Triple

variable {m R d t : Nat} {c x y z w α : Row m} {u v : Int}
  {E L A W G M Q : List (Fin m)} {p i j a b h : Fin m}

namespace Shape

variable (n : Shape c u E p A W α t) (s : Setup c R d u v E p L)
include n s

theorem assemble {r g l : Row m}
    (fw : ∀ k ∈ W, r k ≤ t)
    (fg : ∀ k ∈ ordinary E A W, g k ≤ t)
    (fl : ∀ k ∈ L, l k ≤ min (c k) t)
    (sum : R = (A.map α).sum + (t + 1) + (W.map r).sum +
      ((ordinary E A W).map g).sum + (L.map l).sum) :
    ∃ x : Row m, Feasible c R x ∧ Agree A x α ∧ x p = t + 1 ∧ Agree W x r ∧
      (∀ k, k ≠ p → k ∉ A → x k ≤ t) ∧ Agree (ordinary E A W) x g ∧ Agree L x l := by
  let x : Row m := fun k =>
    if k ∈ A then α k else if k = p then t + 1 else
    if k ∈ W then r k else if k ∈ E then g k else l k
  have xa : Agree A x α := fun k hk => by simp [x, hk]
  have xp : x p = t + 1 := by simp [x, n.pa s]
  have xw : Agree W x r := fun k hk => by simp [x, hk, n.wa hk, n.wp s hk]
  have xg : Agree (ordinary E A W) x g := by
    intro k hk
    obtain ⟨he, ha, hw⟩ := mem_ordinary.mp hk
    simp [x, he, ha, hw, s.ep he]
  have xl : Agree L x l := by
    intro k hk
    have ha : k ∉ A := fun h => s.outside hk (n.ae h)
    have hw : k ∉ W := fun h => s.outside hk (n.we h)
    simp [x, ha, hw, s.lp hk, s.outside hk]
  have small (k) (kp : k ≠ p) (ka : k ∉ A) : x k ≤ t := by
    by_cases hw : k ∈ W
    · rw [xw k hw]
      exact fw k hw
    by_cases he : k ∈ E
    · have hk := mem_ordinary.mpr ⟨he, ka, hw⟩
      rw [xg k hk]
      exact fg k hk
    · have hk := (s.off he).resolve_left kp
      rw [xl k hk]
      exact Nat.le_trans (fl k hk) (Nat.min_le_right ..)
  refine ⟨x, ⟨?_, ?_⟩, xa, xp, xw, small, xg, xl⟩
  · intro k
    by_cases ka : k ∈ A
    · rw [xa k ka]
      exact n.fit k ka
    rcases s.full k with he | rfl | hl
    · have := small k (s.ep he) ka
      have := s.high k he
      have := n.room
      omega
    · rw [xp]
      exact n.room
    · rw [xl k hl]
      exact Nat.le_trans (fl k hl) (Nat.min_le_left ..)
  · rw [n.total_eq s, List.map_congr_left xa, xp, List.map_congr_left xw,
      List.map_congr_left xg, List.map_congr_left xl]
    exact sum.symm

/-- Keep a prescribed split on the witness triple. -/
theorem layout {r : Row m} (total : R = (A.map α).sum + (t + 1) + J R u)
    (vc : v < (↑(W.map c).sum : Int))
    (fw : ∀ k ∈ W, r k ≤ t) (fk : (W.map r).sum ≤ K c v W)
    (fj : (W.map r).sum ≤ J R u)
    (rem : J R u + 1 ≤ (d - 3) * t + H c L t + (W.map r).sum) :
    ∃ x, Layout c R v p L A W α t x ∧ Agree W x r := by
  let M := (d - 3) * t
  let N := J R u - (W.map r).sum
  have hp := s.h_pos n.pos
  have lt : N - min N M < H c L t := by unfold N M; omega
  have len : (ordinary E A W).length = d - 3 := by have := n.len s; omega
  obtain ⟨g, gsum, fg, _⟩ := Batch.allocate_flat (L := ordinary E A W) (t := t)
    (rest_nd s.nd _) (show min N M ≤ (ordinary E A W).length * t by
      rw [len]; exact Nat.min_le_right ..)
  obtain ⟨l, lsum, fl, _⟩ := Batch.allocate_zeros s.ld (fun i => min (c i) t) _
    (Nat.le_of_lt lt)
  have sum : R = (A.map α).sum + (t + 1) + (W.map r).sum +
      ((ordinary E A W).map g).sum + (L.map l).sum := by
    rw [gsum, lsum]
    unfold N
    omega
  obtain ⟨x, hx, xa, xp, xw, small, _, xl⟩ := n.assemble s fw fg fl sum
  refine ⟨x, ⟨hx, xa, xp, small, ?_, ?_⟩, xw⟩
  · apply (witness_iff hx vc).mpr
    rw [List.map_congr_left xw]
    exact fk
  · apply Batch.h_donor
    rw [List.map_congr_left xl, lsum]
    exact lt

theorem normal (total : R = (A.map α).sum + (t + 1) + J R u)
    (vc : v < (↑(W.map c).sum : Int))
    (rem : J R u + 1 ≤ (d - 3) * t + H c L t + min (K c v W) (3 * t)) :
    Normal c R u v E p L A W α t := by
  have hp := s.h_pos n.pos
  let b := min (J R u) (min (K c v W) (3 * t))
  obtain ⟨r, eq, bound, _⟩ := Batch.allocate_flat (t := t) n.wd
    (show b ≤ W.length * t by rw [n.lw]; unfold b; omega)
  obtain ⟨x, lx, _⟩ := n.layout s total vc bound (by unfold b at eq; omega)
    (by unfold b at eq; omega) (by unfold b at eq; omega)
  exact ⟨n, x, lx⟩

end Shape

theorem normal_iff (s : Setup c R d u v E p L) (sh : Shape c u E p A W α t) :
    Normal c R u v E p L A W α t ↔
      R = (A.map α).sum + (t + 1) + J R u ∧ v < (↑(W.map c).sum : Int) ∧
      J R u + 1 ≤ (d - 3) * t + H c L t + min (K c v W) (3 * t) :=
  ⟨fun n => ⟨n.j_eq s, n.v_lt, n.bound s⟩, fun ⟨j, v, rem⟩ => sh.normal s j v rem⟩

#print axioms Shape.assemble
#print axioms Shape.layout
#print axioms normal_iff

end Transfers.Triple
