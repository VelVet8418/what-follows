import TopTools
import PairTools

/-!
# One further transfer after the two end positions are decided

Both extra moves avoid every earlier reply. With positive mass in the
two exclusive parts we can increase both witness sums. With slack at
a large and a small entry we can instead reduce the first peak by one.
-/

namespace Transfers.Joint

variable {m : Nat} {c x y z : Row m} {R s h k : Nat} {u v : Int}
  {X Y B Q : List (Fin m)} {a w : Fin m}

private theorem move_unit (hx : Feasible c R x) (ne : a ≠ w)
    (pos : 0 < x a) (room : x w < c w) (ab : a ∉ B) (wb : w ∉ B)
    (aq : a ∉ Q) (wq : w ∉ Q) :
    ∃ y, Feasible c R y ∧ Transfer a w x y ∧ Agree B y x ∧ Agree Q y x := by
  have := hx.1 a
  obtain ⟨y, hy, ya, yw, off⟩ := fill_pair (B := [a, w]) (r := x)
    (s := x a - 1) (t := x w + 1) hx (by simp [ne]) (List.Perm.refl _)
    (fun _ _ => rfl) (by simp) (by omega) room (by simp; omega)
  exact ⟨y, hy, ⟨ne, by omega, yw, fun j ja jw => (off j ja jw).symm⟩,
    fun j hj => off j (fun e => ab (e ▸ hj)) (fun e => wb (e ▸ hj)),
    fun j hj => off j (fun e => aq (e ▸ hj)) (fun e => wq (e ▸ hj))⟩

/-- A change of one at one selected place, with all other selected places
unchanged, changes the witness sum by exactly one. -/
theorem rise (nd : X.Nodup) (ma : a ∈ X) (gain : y a = x a + 1)
    (off : ∀ i ∈ X, i ≠ a → x i = y i) :
    (X.map y).sum = (X.map x).sum + 1 := by
  have e : (X.erase a).map x = (X.erase a).map y := by
    apply List.map_congr_left
    intro i hi
    obtain ⟨ne, mem⟩ := nd.mem_erase_iff.mp hi
    exact off i mem ne
  have perm := List.perm_cons_erase ma
  rw [(perm.map x).sum_nat, (perm.map y).sum_nat, List.map_cons, List.map_cons,
      List.sum_cons, List.sum_cons, e, gain]
  omega

/-- Move first-row mass from the second witness into the first.
Each of the two witness sums increases. -/
theorem gain_both (hx : Feasible c R x) (nx : X.Nodup) (lx : X.length = h)
    (ny : Y.Nodup) (ly : Y.length = k)
    (cx : (↑(X.map x).sum : Int) = u)
    (cy : v ≤ (↑(Y.map (other c x)).sum : Int))
    (ax : a ∈ X) (ay : a ∉ Y) (wx : w ∉ X) (wy : w ∈ Y)
    (room : x a < c a) (pos : 0 < x w) (ab : a ∉ B) (wb : w ∉ B)
    (aq : a ∉ Q) (wq : w ∉ Q) :
    ∃ y, Feasible c R y ∧ voteN c h k u v y = true ∧ Agree B y x ∧ Agree Q y x := by
  obtain ⟨y, hy, tr, sb, sq⟩ := move_unit (a := w) (w := a) hx (fun e => wx (e ▸ ax)) pos room wb ab wq aq
  refine ⟨y, hy, voteN_true.mpr ⟨⟨X, nx, lx, ?_⟩, ⟨Y, ny, ly, ?_⟩⟩, sb, sq⟩
  · have := rise nx ax tr.gain (fun i hi ia => tr.off i (fun e => wx (e ▸ hi)) ia)
    omega
  · have inc : other c y w = other c x w + 1 := by
      have := tr.loss
      have := hx.1 w
      unfold other
      omega
    have := rise ny wy inc (fun i hi iw =>
      congrArg (c i - ·) (tr.off i iw (fun e => ay (e ▸ hi))))
    omega

/-- The extra unit in the first peak can be moved to a place strictly
below the threshold. Neither coordinate crosses that threshold. -/
theorem lower_first (hx : Feasible c R x) (nx : X.Nodup) (lx : X.length = h)
    (cx : (↑(X.map x).sum : Int) = u + 1)
    (high : ∀ i ∈ X, s ≤ x i) (low : ∀ i, i ∉ X → x i ≤ s)
    (ax : a ∈ X) (wx : w ∉ X) (donor : s < x a)
    (recipient : x w < s) (space : s ≤ c w) (ab : a ∉ B) (wb : w ∉ B)
    (aq : a ∉ Q) (wq : w ∉ Q) :
    ∃ y, Feasible c R y ∧ ¬ AboveN y h u ∧ Agree B y x ∧ Agree Q y x := by
  obtain ⟨y, hy, tr, sb, sq⟩ := move_unit (a := a) (w := w) hx (fun e => wx (e ▸ ax)) (by omega)
    (Nat.lt_of_lt_of_le recipient space) ab wb aq wq
  refine ⟨y, hy, below_top (s := s) nx lx ?_ ?_ ?_, sb, sq⟩
  · have := rise nx ax tr.loss (fun i hi ia => (tr.off i ia (fun e => wx (e ▸ hi))).symm)
    omega
  · intro i hi
    by_cases ia : i = a
    · rw [ia]
      have := tr.loss
      omega
    rw [← tr.off i ia (fun e => wx (e ▸ hi))]
    exact high i hi
  · intro i hi
    by_cases iw : i = w
    · rw [iw, tr.gain]
      omega
    rw [← tr.off i (fun e => hi (e ▸ ax)) iw]
    exact low i hi

#print axioms gain_both
#print axioms lower_first

end Transfers.Joint
