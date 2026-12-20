import TriDeltaFail
import TriDeltaTable

/-!
# Three ways of changing the answer

A hidden raised entry can pay a smaller entry. A large fixed companion
can instead pay any outside entry of height at most t. Finally a unit
can be put onto the witness triple, leaving slack in the tail.
-/

namespace Transfers.Triple.Delta

variable {m R t d k q : Nat} {c z w x y r α β γ : Row m} {u v : Int}
  {A E Y B C G D L M U W Q X P : List (Fin m)} {i j g f p a h : Fin m}
  {S T : List Nat}
variable {mode : Mode}

def Change (c : Row m) (R : Nat) (u v : Int) (Q : List (Fin m)) (x : Row m) : Prop :=
  ∃ y, Feasible c R y ∧ voteN c 3 3 u v y ≠ true ∧ Agree Q y x

namespace Table

variable (table : Table c x R u v E p M C W α t X g)
  (blocks : Blocks M C W L) (s : Setup c R d u v E p L)
  (n : Normal c R u v E p L A W α t) (roles : Roles A α t B C)
include table

theorem pays (free : g ∉ Q) (hx : h ∉ X) (hq : h ∉ Q)
    (lt : x h < t) (room : x h + 1 ≤ c h) : Change c R u v Q x := by
  have gh : g ≠ h := fun eq => hx (eq ▸ table.gx)
  obtain ⟨y, hy, tr⟩ := Batch.move_unit table.hx gh (by rw [table.xg]; omega) room
  have cut : One.Cut y 3 t u X := by
    refine ⟨table.cut.nd, table.cut.len, ?_, ?_, ?_⟩
    · have delta := move_sum table.cut.nd tr
      rw [ite_eq_left table.gx, ite_eq_right hx] at delta
      have := table.cut.cap
      omega
    · intro k hk
      by_cases kg : k = g
      · rw [kg]
        have := tr.loss
        have := table.xg
        omega
      rw [← tr.off k kg (fun eq => hx (eq ▸ hk))]
      exact table.cut.high _ hk
    · intro k out
      by_cases kh : k = h
      · rw [kh, tr.gain]
        omega
      rw [← tr.off k (fun eq => out (eq.symm ▸ table.gx)) kh]
      exact table.cut.low _ out
  exact ⟨y, hy, fun yes => cut.fails (voteN_true.mp yes).1, (Batch.transfer_agree tr free hq).symm⟩

include n

theorem yes : voteN c 3 3 u v x = true :=
  voteN_true.mpr ⟨table.cut.passes, W, n.wd, n.lw,
    (witness_iff table.hx n.v_lt).mpr (Nat.le_of_eq table.sum)⟩

include blocks

omit n in
theorem outside_W (hw : h ∈ W) : h ∉ X := fun hit =>
  (List.mem_append.mp (table.cover hit)).elim (fun hm => blocks.mw h hm hw)
    (fun hc => blocks.cw h hc hw)

omit n in
theorem outside_L (hl : h ∈ L) : h ∉ X := fun hit =>
  (List.mem_append.mp (table.cover hit)).elim (fun hm => blocks.ml h hm hl)
    (fun hc => blocks.cl h hc hl)

include s

theorem to_zero (free : g ∉ Q) (hw : h ∈ W) (hq : h ∉ Q) (zero : x h = 0) :
    Change c R u v Q x :=
  table.pays free (table.outside_W blocks hw) hq (by rw [zero]; exact n.pos)
    (by rw [zero]; exact s.pos h)

include roles

omit blocks s n in
theorem large (unpaid : ¬ C ⊆ Q) (hx : h ∉ X) (hq : h ∉ Q) (room : t + 1 ≤ c h) :
    Change c R u v Q x := by
  obtain ⟨a, ha, aq⟩ : ∃ a ∈ C, a ∉ Q := by
    apply Classical.byContradiction
    intro none
    exact unpaid fun {a} ha => Decidable.byContradiction fun miss => none ⟨a, ha, miss⟩
  have cut : One.Cut x 3 (t + 1) (u + 1) X :=
    ⟨table.cut.nd, table.cut.len, table.cut.cap, table.high (List.ne_nil_of_mem ha),
      fun k hk => Nat.le_succ_of_le (table.cut.low k hk)⟩
  have big := roles.large a ha
  rw [← table.same a ha] at big
  obtain ⟨y, hy, fail, eq⟩ := One.restore table.hx cut (table.cx ha) big hx
    (Nat.lt_succ_of_le (table.cut.low h hx)) room aq hq
  exact ⟨y, hy, fun yes => fail (voteN_true.mp yes).1, eq⟩

/-- Adding a unit to an unobserved zero in W makes the witness too
expensive. The payment either comes from L or L already has slack. -/
theorem add_to_w (up : Upper c R d u v E p L)
    (hw : h ∈ W) (hq : h ∉ Q) (zero : x h = 0)
    (ax : a ∉ X) (aw : a ∉ W) (aq : a ∉ Q) (pos : 0 < x a)
    (slack : a ∈ L ∨ (L.map x).sum < H c L t) : Change c R u v Q x := by
  have ah : a ≠ h := fun eq => aw (eq.symm ▸ hw)
  have out := table.outside_W blocks hw
  obtain ⟨y, hy, tr⟩ := Batch.move_unit table.hx ah pos (by rw [zero]; exact s.pos h)
  have agree : Agree X y x := (Batch.transfer_agree tr ax out).symm
  have cut : One.Cut y 3 t (u + 1) X := by
    refine ⟨table.cut.nd, table.cut.len, by rw [List.map_congr_left agree, table.cut.cap], ?_, ?_⟩
    · intro k hk
      rw [agree k hk]
      exact table.cut.high k hk
    · intro k miss
      have := table.cut.low k miss
      by_cases ka : k = a
      · subst k
        have := tr.loss
        omega
      by_cases kh : k = h
      · rw [kh, tr.gain, zero]
        exact n.pos
      rw [← tr.off k ka kh]
      exact this
  have yp : y p ≤ t + 1 := by
    have := table.xp
    by_cases pa : p = a
    · subst a
      have := tr.loss
      omega
    rw [← tr.off p pa (n.wp s hw).symm]
    exact this
  have fixed (k) (hk : k ∈ A) (big : t + 1 < α k) : y k = α k := by
    have kc := (roles.split hk).resolve_left (fun hb => Nat.not_lt_of_ge (roles.movable k hb) big)
    exact (agree k (table.cx kc)).trans (table.same k kc)
  have over : (W.map y).sum = K c v W + 1 := by
    have step := move_sum n.wd tr
    rw [ite_eq_left hw, ite_eq_right aw, table.sum] at step
    omega
  have tail : (L.map y).sum < H c L t := by
    have le : (L.map x).sum ≤ H c L t := mass_sum_le
      (fun i hi => Nat.le_min.mpr ⟨table.hx.1 i, table.cut.low i (table.outside_L blocks hi)⟩)
    have step := move_sum s.ld tr
    rw [ite_eq_right (blocks.wl h hw)] at step
    by_cases al : a ∈ L
    · rw [ite_eq_left al] at step
      omega
    rw [ite_eq_right al] at step
    have := slack.resolve_left al
    omega
  have no := failure s up n hy cut table.inc table.gx ((agree g table.gx).trans table.xg)
    (blocks.mw g table.gm) yp fixed over tail
  exact ⟨y, hy, fun yes => no (voteN_true.mp yes).2, (Batch.transfer_agree tr aq hq).symm⟩

theorem from_tail (up : Upper c R d u v E p L) (hw : h ∈ W) (hq : h ∉ Q)
    (zero : x h = 0) (clear : Untouched Q L) (pos : 0 < (L.map x).sum) :
    Change c R u v Q x := by
  obtain ⟨a, ha, pa⟩ : ∃ a ∈ L, 0 < x a := by
    apply Classical.byContradiction
    intro none
    exact Nat.ne_of_gt pos (zero_sum (fun a ha =>
      Nat.eq_zero_of_not_pos fun hit => none ⟨a,ha,hit⟩))
  exact table.add_to_w blocks s n roles up hw hq zero (table.outside_L blocks ha)
    (fun hit => blocks.wl a hit ha) (clear a ha) pa (.inl ha)

end Table

#print axioms Table.add_to_w
#print axioms Table.from_tail

end Transfers.Triple.Delta
