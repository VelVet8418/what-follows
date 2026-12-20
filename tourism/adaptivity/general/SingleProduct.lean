import SingleBase
import Product
import Strategies

/-!
# Two independent reply schedules

When W has at least s+1 units, preserve its total and reserve s and a
positive value for the last two unqueried positions. Moving one unit
between these two positions overtakes the minimum in the selected set X.
Both second-row witnesses include W, so their sums are unaffected.
-/

namespace Transfers.One

variable {m : Nat} {c x y z r : Row m} {R h k s d : Nat} {u v : Int}
  {B W X U : List (Fin m)} {p q : Fin m}

/-- Set aside a full place and a positive donor, and distribute the
remaining units within the old bound on every other place. -/
private theorem reserve (nd : W.Nodup) (small : ∀ t ∈ W, z t ≤ s)
    (many : s + 1 ≤ (W.map z).sum) :
    ∃ (a : Nat) (L : List Nat), 0 < a ∧ a ≤ s ∧ W.length = L.length + 2 ∧
      (W.map z).sum = s + a + L.sum ∧ ∀ n ∈ L, n ≤ s := by
  have upper := mass_sum_le (y := fun _ => s) small
  have pos : 0 < s := by
    by_cases zero : s = 0
    · simp [zero, List.map_const', List.sum_replicate_nat] at upper
      omega
    · omega
  cases W with
  | nil => simp at many
  | cons i W =>
    cases W with
    | nil =>
      have := small i List.mem_cons_self
      simp at many
      omega
    | cons j T =>
      let n := ((i :: j :: T).map z).sum
      let a := min s (n - s)
      have range : 0 < a ∧ a ≤ s ∧ s + a ≤ n := by
        change s + 1 ≤ n at many
        unfold a
        omega
      have rem : n - s - a ≤ (T.map fun _ => s).sum := by
        change n ≤ _ at upper
        rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons] at upper
        unfold a
        omega
      have nt := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2
      obtain ⟨w, sum, bound, _⟩ := allocate_bounded nt z (fun _ => 0) (fun _ => s)
        (n - s - a) (fun _ _ => Nat.zero_le _)
        (by simp [List.map_const', List.sum_replicate_nat]) rem
      refine ⟨a, T.map w, range.1, range.2.1, by simp, ?_, ?_⟩
      · change n = _
        omega
      · intro b hb
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
        exact (bound t ht).2

private structure Block (z : Row m) (W : List (Fin m)) (s : Nat) (a b : Row m) : Prop where
  baseline : (W.map a).sum = (W.map z).sum
  raised : (W.map b).sum = (W.map z).sum
  small : ∀ t ∈ W, a t ≤ s
  bound : ∀ t ∈ W, b t ≤ s + 1
  gain : ∃ t ∈ W, s < b t

private theorem fill_block {a b n : Nat} (nd : W.Nodup) (places : (p :: q :: U).Perm W)
    (low : ∀ t ∈ U, r t ≤ n) (ap : a ≤ n) (bq : b ≤ n)
    (sum : (W.map z).sum = a + b + (U.map r).sum) :
    ∃ x, x p = a ∧ (W.map x).sum = (W.map z).sum ∧ (∀ t ∈ W, x t ≤ n) ∧
      (∀ t, t ≠ p → t ≠ q → x t = r t) := by
  have nd' := places.nodup_iff.mpr nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at nd'
  let x : Row m := fun t => if t = p then a else if t = q then b else r t
  have xp : x p = a := by simp [x]
  have xq : x q = b := by simp [x, Ne.symm nd'.1.1]
  have away : ∀ t, t ≠ p → t ≠ q → x t = r t := by
    intro t tp tq
    simp [x, tp, tq]
  have same : ∀ t ∈ U, x t = r t :=
    fun _ ht => away _ (fun e => nd'.1.2 (e ▸ ht)) (fun e => nd'.2.1 (e ▸ ht))
  refine ⟨x, xp, ?_, ?_, away⟩
  · rw [← (places.map x).sum_nat, List.map_cons, List.map_cons, List.sum_cons,
      List.sum_cons, xp, xq, List.map_congr_left same, ← Nat.add_assoc, sum]
  · intro t ht
    rcases List.mem_cons.mp (places.mem_iff.mpr ht) with rfl | ht
    · exact xp ▸ ap
    rcases List.mem_cons.mp ht with rfl | ht
    · exact xq ▸ bq
    rw [same t ht]
    exact low t ht

private theorem block_play (nd : W.Nodup) (small : ∀ t ∈ W, z t ≤ s)
    (many : s + 1 ≤ (W.map z).sum) : Plays W z (Block z W s) := by
  obtain ⟨a, L, pos, le, len, sum, narrow⟩ := reserve nd small many
  apply play_pair nd len
  intro p q U places r vals _
  have low : ∀ t ∈ U, r t ≤ s := fun t ht =>
    narrow _ (vals.mem_iff.mp (List.mem_map_of_mem (f := r) ht))
  rw [← vals.sum_nat] at sum
  obtain ⟨x, _, sx, bx, ox⟩ := fill_block nd places low (Nat.le_refl s) le sum
  obtain ⟨y, yp, sy, by', oy⟩ := fill_block (b := a - 1) (z := z) nd places
    (fun t ht => Nat.le_succ_of_le (low t ht)) (Nat.le_refl (s + 1))
    (by omega) (by omega)
  have hp := places.mem_iff.mp List.mem_cons_self
  exact ⟨x, y, ⟨sx, sy, bx, by', p, hp, by omega⟩,
    fun t tp tq => ⟨ox t tp tq, oy t tp tq⟩⟩

/-- Replacing only W preserves feasibility and the sum of any
second-row witness that includes every member of W. -/
private theorem preserve (nd : W.Nodup) (hx : Feasible c R x)
    (fixed : ∀ t ∈ W, x t = z t) (above : Supports (other c x) k v W)
    (eq : (W.map r).sum = (W.map z).sum) (fit : ∀ t ∈ W, r t ≤ c t) :
    Feasible c R (mix W x r) ∧ AboveN (other c (mix W x r)) k v := by
  have off : ∀ t, t ∉ W → mix W x r t = x t := by
    intro t ht
    simp [mix, ht]
  have onW : ∀ t ∈ W, mix W x r t = r t := by
    intro t ht
    simp [mix, ht]
  have bounded (t) : mix W x r t ≤ c t := by
    by_cases ht : t ∈ W
    · rw [onW t ht]
      exact fit t ht
    rw [off t ht]
    exact hx.1 t
  have same : (W.map (mix W x r)).sum = (W.map x).sum := by
    rw [List.map_congr_left onW, List.map_congr_left fixed, eq]
  obtain ⟨Y, ny, len, sub, pass⟩ := above
  refine ⟨⟨bounded, (total_eq_of_partial_sum nd off same).trans hx.2⟩, Y, ny, len, ?_⟩
  have := sum_on_superset nd ny sub off same
  have := mass_other_sum (U := Y) (fun t _ => bounded t)
  have := mass_other_sum (U := Y) (fun t _ => hx.1 t)
  omega

private theorem keep_cut (cut : Cut x h s u X) (sep : ∀ t ∈ W, t ∉ X)
    (small : ∀ t ∈ W, r t ≤ s) : Cut (mix W x r) h s u X := by
  have same : ∀ t ∈ X, mix W x r t = x t := by
    intro t ht
    have tw : t ∉ W := fun e => sep t e ht
    simp [mix, tw]
  refine ⟨cut.nd, cut.len, ?_, ?_, ?_⟩
  · rw [List.map_congr_left same]
    exact cut.cap
  · intro t ht
    rw [same t ht]
    exact cut.high t ht
  · intro t ht
    by_cases tw : t ∈ W
    · simpa [mix, tw] using small t tw
    · simpa [mix, tw] using cut.low t ht

/-- The independent schedules on B and W require one fewer question
than their respective sizes, and the two lower bounds add. -/
theorem product_bound (ok : AdaptiveAtMost c R (voteN c h k u v) d)
    (left : Plays B z (fun x y => ∃ X, Endpoints c z R h k s u v W X x y))
    (sep : ∀ t ∈ B, t ∉ W) (nd : W.Nodup) (room : ∀ t ∈ W, s + 1 ≤ c t)
    (small : ∀ t ∈ W, z t ≤ s) (many : s + 1 ≤ (W.map z).sum) :
    B.length + W.length ≤ d + 2 := by
  apply play_product ok left (block_play nd small many) sep
  rintro x y a b ⟨X, ends⟩ block
  have fitA (t) (ht : t ∈ W) := Nat.le_trans (Nat.le_succ_of_le (block.small t ht)) (room t ht)
  have fitB (t) (ht : t ∈ W) := Nat.le_trans (block.bound t ht) (room t ht)
  obtain ⟨xa, _⟩ := preserve nd ends.hx (fun t ht => (ends.fixed t ht).1)
    ends.left block.baseline fitA
  obtain ⟨ya, ya'⟩ := preserve nd ends.hy (fun t ht => (ends.fixed t ht).2)
    ends.right block.baseline fitA
  obtain ⟨xb, xb'⟩ := preserve nd ends.hx (fun t ht => (ends.fixed t ht).1)
    ends.left block.raised fitB
  have fail := (keep_cut ends.cut ends.sep block.small).fails
  have passA : voteN c h k u v (mix W y a) = true :=
    voteN_true.mpr ⟨(keep_cut ends.raised ends.sep block.small).passes, ya'⟩
  obtain ⟨p, hp, gain⟩ := block.gain
  have passB : voteN c h k u v (mix W x b) = true := by
    apply voteN_true.mpr
    refine ⟨overtake ends.cut ends.att ?_ (ends.sep p hp) ?_, xb'⟩
    · intro t ht
      have tw : t ∉ W := fun e => ends.sep t e ht
      simp [mix, tw]
    · simpa [mix, hp] using gain
  exact ⟨xa, ya, xb, fun e => fail (voteN_true.mp (e.trans passA)).1,
    fun e => fail (voteN_true.mp (e.trans passB)).1⟩

#print axioms product_bound

end Transfers.One
