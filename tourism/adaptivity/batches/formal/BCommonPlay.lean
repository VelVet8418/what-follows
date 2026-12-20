import BCommonMoves
import BJumpList
import Product

/-!
# The three special columns when two candidate pairs differ

The ordinary list can commit to its passing endpoint. Independently,
the first of the three special questions receives zero. Two places
then remain and at least one is eligible to hold the companion value.
With the companion in place, either group alone can turn a passing
table into a failing one.
-/

namespace Transfers.Batch.Common

variable {m : Nat} {c x y z r : Row m} {R d A t : Nat} {u v : Int}
  {E L M D C Q W : List (Fin m)} {p i j a b h : Fin m}

/-- Exchange the two terminal outcomes without changing any reply. -/
private theorem reversed {P : Row m → Row m → Prop} (play : Plays M z P) :
    Plays M z (fun x y => P y x) := by
  induction play with
  | last finish =>
    obtain ⟨x, y, good, off⟩ := finish
    exact .last ⟨y, x, good, fun k ki kj => (off k ki kj).symm⟩
  | step nd ne answer _ ih => exact .step nd ne answer ih

private structure Share (c : Row m) (W : List (Fin m)) (A : Nat) (r : Row m) : Prop where
  sum : (W.map r).sum = A
  fits : ∀ k ∈ W, r k ≤ c k

private def Special (c : Row m) (a b h : Fin m) (A : Nat) (x y : Row m) : Prop :=
  Share c [a,b,h] A x ∧ Share c [a,b,h] A y ∧
    ∃ k, (k = a ∨ k = h) ∧ x k = A ∧ y k = A - 1 ∧
      (∀ w ∈ [a,b,h], w ≠ k → x w = 0 ∧ y w ≤ 1)

/-- Reserve the eligible place i for the companion, and j for the zero
to which it can donate. -/
private theorem special_pair (pos : ∀ k, 0 < c k) (nd : [a,b,h].Nodup)
    (aa : A ≤ c a) (ah : A ≤ c h) (large : 0 < A)
    (loc : (i :: j :: M).Perm [a,b,h]) (legal : i ≠ b)
    (values : (M.map r).Perm [0]) :
    ∃ x y, Special c a b h A x y ∧ ∀ k, k ≠ i → k ≠ j → x k = r k ∧ y k = r k := by
  have info := loc.nodup_iff.mpr nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at info
  have choice : i = a ∨ i = h := by
    have := loc.mem_iff.mp List.mem_cons_self
    simpa [legal] using this
  have fit : A ≤ c i := by rcases choice with rfl | rfl <;> assumption
  let x : Row m := fun k => if k = i then A else if k = j then 0 else r k
  let y : Row m := fun k => if k = i then A - 1 else if k = j then 1 else r k
  have xi : x i = A := by simp [x]
  have yi : y i = A - 1 := by simp [y]
  have xj : x j = 0 := by simp [x, Ne.symm info.1.1]
  have yj : y j = 1 := by simp [y, Ne.symm info.1.1]
  have off : ∀ k, k ≠ i → k ≠ j → x k = r k ∧ y k = r k := by
    intro k ki kj
    simp [x, y, ki, kj]
  have rem : ∀ k ∈ M, x k = r k ∧ y k = r k := by
    intro k hk
    exact off k (fun e => info.1.2 (e ▸ hk)) (fun e => info.2.1 (e ▸ hk))
  have low : ∀ k ∈ [a,b,h], k ≠ i → x k = 0 ∧ y k ≤ 1 := by
    intro k hk ki
    have whereK := (List.mem_cons.mp (loc.mem_iff.mpr hk)).resolve_left ki
    rcases List.mem_cons.mp whereK with rfl | km
    · rw [xj, yj]
      exact ⟨rfl, Nat.le_refl _⟩
    · have rz : r k = 0 := List.mem_singleton.mp
        (values.mem_iff.mp (List.mem_map_of_mem (f := r) km))
      rw [(rem k km).1, (rem k km).2, rz]
      exact ⟨rfl, Nat.zero_le _⟩
  refine ⟨x, y, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, i, choice, xi, yi, low⟩, off⟩
  · rw [← (loc.map x).sum_nat, List.map_cons, List.map_cons, List.sum_cons,
      List.sum_cons, xi, xj, List.map_congr_left (fun k hk => (rem k hk).1), values.sum_nat]
    simp
  · intro k hk
    by_cases eq : k = i
    · rw [eq, xi]
      exact fit
    rw [(low k hk eq).1]
    exact Nat.zero_le _
  · rw [← (loc.map y).sum_nat, List.map_cons, List.map_cons, List.sum_cons,
      List.sum_cons, yi, yj, List.map_congr_left (fun k hk => (rem k hk).2), values.sum_nat]
    simp only [List.sum_cons, List.sum_nil]
    omega
  · intro k hk
    by_cases eq : k = i
    · rw [eq, yi]
      exact Nat.le_trans (Nat.sub_le ..) fit
    exact Nat.le_trans (low k hk eq).2 (pos k)

private theorem special_play (pos : ∀ k, 0 < c k) (nd : [a,b,h].Nodup)
    (aa : A ≤ c a) (ah : A ≤ c h) (large : 0 < A) (z : Row m) :
    Plays [a,b,h] z (Special c a b h A) := by
  apply play_pair (L := [0]) nd rfl
  intro i j M loc r values _
  by_cases ib : i = b
  · have ij : i ≠ j := fun e =>
      (List.nodup_cons.mp (loc.nodup_iff.mpr nd)).1 (by simp [e])
    have jb : j ≠ b := fun e => ij (ib.trans e.symm)
    obtain ⟨x, y, good, same⟩ := special_pair pos nd aa ah large
      ((List.Perm.swap i j M).trans loc) jb values
    exact ⟨x, y, good, fun k ki kj => same k kj ki⟩
  · exact special_pair pos nd aa ah large loc ib values

private theorem share_feasible (hx : Feasible c R x) (nd : W.Nodup)
    (eq : (W.map x).sum = A) (share : Share c W A r) :
    Feasible c R (mix W x r) := by
  have onW : ∀ k ∈ W, mix W x r k = r k := fun k hk => by simp [mix, hk]
  have off : ∀ k, k ∉ W → mix W x r k = x k := fun k hk => by simp [mix, hk]
  constructor
  · intro k
    by_cases hk : k ∈ W
    · rw [onW k hk]
      exact share.fits k hk
    rw [off k hk]
    exact hx.1 k
  · apply Eq.trans _ hx.2
    apply total_eq_of_partial_sum nd off
    rw [List.map_congr_left onW, share.sum, eq]

/-- Realize a boundary move with zeros on both members of the witness.
The outside mass fits in the ordinary columns because J ≤ t. -/
private theorem zero_witness (s : Setup c R d u v E p L) (bounds : Bounds c R u v E p L)
    (n : Normal c R u v E p L a b h A t) :
    ∃ (z : Row m) (j : Fin m), j ∈ L ∧ Jump c R u E z p j a ∧
      z a = A ∧ z p = t ∧ z b = 0 ∧ z h = 0 := by
  have rem : J R u + 1 ≤ (rest E a b h).length * t + H c L t + (0 + 0) := by
    have lower := Nat.mul_le_mul_right t (n.g_pos s)
    rw [Nat.one_mul] at lower
    have := bounds.j_le_t n
    have := n.h_pos s
    omega
  obtain ⟨w, l, wb, wh⟩ := n.toShape.layout s (B := 0) (C := 0) (n.j_eq s)
    n.v_lt (Nat.zero_le _) (Nat.zero_le _) (by simp) (by simp) rem
  obtain ⟨j, hj, less⟩ := l.donor
  have pj := (s.lp hj).symm
  have xp := l.xp
  obtain ⟨z, hz, tr⟩ := move_unit l.hx pj (by omega) (by omega)
  have fixed (k) (hk : k ∈ E) : z k = w k :=
    (tr.off k (s.ep hk) (fun e => s.outside hj (e ▸ hk))).symm
  have za := (fixed a n.ha).trans l.xa
  have zp : z p = t := Nat.add_right_cancel (tr.loss.symm.trans xp)
  have aj : a ≠ j := fun e => s.outside hj (e ▸ n.ha)
  have gain := tr.gain
  refine ⟨z, j, hj, ⟨hz, s.mp, s.outside hj, pj, s.ep n.ha, aj, by omega,
    by rw [zp]; exact n.room, by rw [zp, za, Nat.add_comm]; exact n.cap, ?_⟩,
    za, zp, (fixed b n.hb).trans wb, (fixed h n.hh).trans wh⟩
  intro k kp ka
  have order := n.order
  rw [zp, za]
  by_cases kj : k = j
  · rw [kj]
    omega
  rw [← tr.off k kp kj]
  have := l.small k kp ka
  omega

private theorem combine {g f : Fin m} {x' y' : Row m}
    (n : Normal c R u v E p L a b h A t)
    (n' : Normal c R u v E p L h b a A t) (large : t + 1 < A)
    (za : z a = A) (zp : z p = t) (zb : z b = 0) (zh : z h = 0)
    (nd : [a,b,h].Nodup) (sep : ∀ k ∈ j :: M, k ∉ [a,b,h])
    (ends : ListEnds c z R p j a M x y g f) (special : Special c a b h A x' y') :
    Feasible c R (mix [a,b,h] y x') ∧ Feasible c R (mix [a,b,h] x x') ∧
      Feasible c R (mix [a,b,h] y y') ∧
      vote c u v (mix [a,b,h] y x') ≠ vote c u v (mix [a,b,h] x x') ∧
      vote c u v (mix [a,b,h] y x') ≠ vote c u v (mix [a,b,h] y y') := by
  let W := [a,b,h]
  have fixed (k) (hk : k ∈ W) :=
    ends.off k (fun e => sep k e hk)
  have fa : f = a := ends.fixed (fun e => sep a (List.mem_cons_of_mem _ e) List.mem_cons_self)
  have gw : g ∉ W := sep g (List.mem_cons_of_mem _ ends.mg)
  have zs : (W.map z).sum = A := by simp [W, za, zb, zh]
  have xs : (W.map x).sum = A := by
    rw [List.map_congr_left (fun k hk => (fixed k hk).1), zs]
  have ys : (W.map y).sum = A := by
    rw [List.map_congr_left (fun k hk => (fixed k hk).2), zs]
  obtain ⟨sx, sy, k, choice, xk, yk, zero⟩ := special
  have kw : k ∈ W := by rcases choice with rfl | rfl <;> simp [W]
  have kg : k ≠ g := fun e => gw (e ▸ kw)
  have xg := ends.xg.trans zp
  have yg : y g = t + 1 := by rw [ends.yg, zp]
  have cap := n.cap
  have order := n.order
  have low (i) (iw : i ∉ W) : x i ≤ t ∧ y i ≤ t + 1 := by
    by_cases ig : i = g
    · rw [ig, xg, yg]
      omega
    have ne : i ≠ f := fun e => iw (by simp [W, e, fa])
    have := ends.small i ig ne
    omega
  have passed : vote c u v (mix W y x') = true := by
    apply vote_true.mpr
    refine ⟨⟨k, g, kg, ?_⟩, ?_⟩
    · simp only [mix, ite_eq_left kw, ite_eq_right gw, xk, yg]
      omega
    · have spare (i) (hi : i ∈ W) (ne : i ≠ k) :
          other c (mix W y x') i = c i := by
        simp [other, mix, hi, (zero i hi ne).1]
      rcases choice with rfl | rfl
      · exact ⟨b, h, n.bh, by rw [spare b (by simp [W]) n.ab.symm,
          spare h (by simp [W]) n.ah.symm]; exact n.v_lt⟩
      · exact ⟨b, a, n'.bh, by rw [spare b (by simp [W]) n'.ab.symm,
          spare a (by simp [W]) n'.ah.symm]; exact n'.v_lt⟩
  have noX : ¬ Above (mix W x x') u := by
    apply band (a := k) (A := A) (by simp [mix, kw, xk]) order (Int.le_of_eq cap)
    intro i ik
    by_cases iw : i ∈ W
    · simp [mix, iw, (zero i iw ik).1]
    · simpa [mix, iw] using (low i iw).1
  have noY : ¬ Above (mix W y y') u := by
    apply band (a := k) (A := A - 1) (t := t + 1) (by simp [mix, kw, yk])
      (by omega) (by omega)
    intro i ik
    by_cases iw : i ∈ W
    · have := (zero i iw ik).2
      rw [mix, ite_eq_left iw]
      omega
    · simpa [mix, iw] using (low i iw).2
  exact ⟨share_feasible ends.hy nd ys sx, share_feasible ends.hx nd xs sx,
    share_feasible ends.hy nd ys sy, fun e => noX (vote_true.mp (e.symm.trans passed)).1,
    fun e => noY (vote_true.mp (e.symm.trans passed)).1⟩

/-- Two intersecting but unequal witnesses cannot exchange the two
companion roles. The ordinary group needs d-1 queries and the special
group needs two more. -/
theorem clash (s : Setup c R d u v E p L) (bounds : Bounds c R u v E p L)
    (n : Normal c R u v E p L a b h A t)
    (n' : Normal c R u v E p L h b a A t) (large : t + 1 < A) : False := by
  obtain ⟨z, j, jl, jump, za, zp, zb, zh⟩ := zero_witness s bounds n
  let M := p :: rest E a b h
  have nd : M.Nodup := List.nodup_cons.mpr
    ⟨fun e => s.mp ((mem_rest s.nd).mp e).1, rest_nd s.nd a b h⟩
  have miss : j ∉ M := fun e => (List.mem_cons.mp e).elim (s.lp jl)
    (fun h => s.outside jl ((mem_rest s.nd).mp h).1)
  have sep : ∀ k ∈ j :: M, k ∉ [a,b,h] := by
    intro k hk
    have contain (l) (hl : l ∈ [a,b,h]) : l ∈ E := by
      simp at hl
      rcases hl with rfl | rfl | rfl
      · exact n.ha
      · exact n.hb
      · exact n.hh
    rcases List.mem_cons.mp hk with rfl | hk
    · exact fun hw => s.outside jl (contain _ hw)
    rcases List.mem_cons.mp hk with rfl | hk
    · exact fun hw => s.mp (contain _ hw)
    obtain ⟨_, ka, kb, kh⟩ := (mem_rest s.nd).mp hk
    simp [ka, kb, kh]
  have am : a ∉ M := fun e => sep a (List.mem_cons_of_mem _ e) List.mem_cons_self
  have room (k) (hk : k ∈ M) : z p + 1 ≤ c k := by
    rw [zp]
    rcases List.mem_cons.mp hk with rfl | hk
    · exact n.room
    exact Nat.le_trans n.room (s.high k ((mem_rest s.nd).mp hk).1)
  have length : M.length + 1 = d := n.len s
  have size : 2 + (if a ∈ M then 1 else 0) ≤ M.length := by
    rw [ite_eq_right am]
    have := s.three
    omega
  have first := reversed (list_rule jump nd List.mem_cons_self miss room
    (fun hit => False.elim (am hit)) size)
  have triple : [a,b,h].Nodup := by simp [n.ab, n.ah, n.bh]
  have second := special_play s.pos triple n.fit n'.fit (by omega) z
  have bound := play_product s.ok first second sep (by
    rintro y x x' y' ⟨g, f, ends⟩ special
    exact combine n n' large za zp zb zh triple sep ends special)
  simp only [List.length_cons, List.length_nil] at bound
  omega

#print axioms clash

end Transfers.Batch.Common
