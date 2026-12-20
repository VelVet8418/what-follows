import BDeltaCount
import BDeltaFailure

/-!
# Opposite completions after timed replies

The passing completion has a companion e, the raised place f, a last
small place w, a zero j in the witness pair, and the tail pivot l.
The counting argument supplies one of the available unobserved moves.
-/

namespace Transfers.Batch.Delta

variable {m : Nat} {c x y : Row m} {R d A t : Nat} {u v : Int}
  {p a b h e f w j l : Fin m} {E L Q : List (Fin m)} {φ : Timing}

structure Ready (c : Row m) (R : Nat) (v : Int) (E : List (Fin m)) (p : Fin m)
    (L : List (Fin m)) (a b h : Fin m) (A t : Nat) (x : Row m)
    (e f w j l : Fin m) (φ : Timing) : Prop where
  hx : Feasible c R x
  roles : Roles E p a b h A t x e f
  pair : x b + x h = K c v b h
  side : j = b ∨ j = h
  zero : x j = 0
  we : w ≠ e
  wf : w ≠ f
  wb : w ≠ b
  wh : w ≠ h
  room : t + 1 ≤ c w
  tail : l ∈ L
  plain : φ.cost = 0 → x w < t ∧ 0 < x l
  paid : φ.cost = 1 → 0 < x w ∧ x l < min (c l) t

/-- Transfer a unit from one of the two selected entries to an
unobserved place without crossing the separating level t. -/
private theorem weaken (hx : Feasible c R x) (ef : e ≠ f)
    (sum : (↑(x e + x f) : Int) = u + 1) (above : t < x e) (high : t ≤ x f)
    (small : ∀ i, i ≠ e → i ≠ f → x i ≤ t) (je : j ≠ e) (jf : j ≠ f)
    (low : x j < t) (room : t ≤ c j) (me : e ∉ Q) (mj : j ∉ Q) :
    ∃ y, Feasible c R y ∧ ¬ Above y u ∧ Agree Q x y := by
  obtain ⟨y, hy, tr⟩ := move_unit hx je.symm (by omega) (by omega)
  have yf := tr.off f ef.symm jf.symm
  have := tr.loss
  refine ⟨y, hy, below_pair ef.symm ?_ ?_, transfer_agree tr me mj⟩
  · omega
  · intro i ie if'
    have le : y i ≤ t := by
      by_cases ij : i = j
      · rw [ij, tr.gain]
        omega
      rw [← tr.off i ie ij]
      exact small i ie if'
    omega

namespace Ready

variable (r : Ready c R v E p L a b h A t x e f w j l φ)
include r

theorem passing (n : Normal c R u v E p L a b h A t) : vote c u v x = true := by
  refine vote_true.mpr ⟨⟨e, f, r.roles.ef, ?_⟩, b, h, n.bh, ?_⟩
  · rw [r.roles.xe, r.roles.xf]
    have := n.cap
    omega
  · exact (pair_pass_iff r.hx n.k_eq).mpr (Nat.le_of_eq r.pair)

private theorem zero_facts (s : Setup c R d u v E p L)
    (n : Normal c R u v E p L a b h A t) :
    j ∈ E ∧ j ≠ e ∧ j ≠ f ∧ t + 1 ≤ c j := by
  rcases r.side with rfl | rfl
  · exact ⟨n.hb, r.roles.eb.symm, r.roles.fb.symm, Nat.le_trans n.room (s.high _ n.hb)⟩
  · exact ⟨n.hh, r.roles.eh.symm, r.roles.fh.symm, Nat.le_trans n.room (s.high _ n.hh)⟩

private theorem receiver (s : Setup c R d u v E p L)
    (n : Normal c R u v E p L a b h A t) (openPlace : w ∉ Q ∨ j ∉ Q) :
    ∃ k, k ∉ Q ∧ k ≠ e ∧ k ≠ f ∧ x k ≤ t ∧ (φ.cost = 0 → x k < t) ∧ t + 1 ≤ c k := by
  rcases openPlace with mw | mj
  · exact ⟨w, mw, r.we, r.wf, r.roles.small w r.we r.wf,
      fun fee => (r.plain fee).1, r.room⟩
  · obtain ⟨_, je, jf, room⟩ := r.zero_facts s n
    exact ⟨j, mj, je, jf, r.roles.small j je jf, fun _ => by rw [r.zero]; exact n.pos, room⟩

/-- Either the pivot still has a positive unit, or the unobserved
last small place holds the unit removed from the pivot earlier. -/
private theorem spill (s : Setup c R d u v E p L) (n : Normal c R u v E p L a b h A t)
    (rigid : Rigid c R u v E p L a b h A t) (mj : j ∉ Q)
    (choice : (φ.cost = 0 ∧ l ∉ Q) ∨ (φ.cost = 1 ∧ w ∉ Q)) :
    ∃ y, Feasible c R y ∧ ¬ Above (other c y) v ∧ Agree Q x y := by
  have le := (separated s r.roles.em r.tail).symm
  have lf := (separated s r.roles.fm r.tail).symm
  obtain ⟨z, mz, ze, zf, zb, zh, pos, slack⟩ :
      ∃ z, z ∉ Q ∧ z ≠ e ∧ z ≠ f ∧ z ≠ b ∧ z ≠ h ∧ 0 < x z ∧
        (z = l ∨ x l < min (c l) t) := by
    rcases choice with ⟨fee, ml⟩ | ⟨fee, mw⟩
    · exact ⟨l, ml, le, lf, (separated s (List.mem_cons_of_mem p n.hb) r.tail).symm,
        (separated s (List.mem_cons_of_mem p n.hh) r.tail).symm,
        (r.plain fee).2, .inl rfl⟩
    · exact ⟨w, mw, r.we, r.wf, r.wb, r.wh, (r.paid fee).1, .inr (r.paid fee).2⟩
  obtain ⟨je', je, jf, room⟩ := r.zero_facts s n
  have zj : z ≠ j := fun eq => r.side.elim (fun h => zb (eq.trans h)) (fun h => zh (eq.trans h))
  obtain ⟨y, hy, tr⟩ := move_unit r.hx zj pos (by rw [r.zero]; omega)
  have roles : Roles E p a b h A t y e f := by
    refine ⟨r.roles.em, r.roles.fm, r.roles.eb, r.roles.eh, r.roles.fb, r.roles.fh, r.roles.ef,
      r.roles.fixed, (tr.off e ze.symm je.symm).symm.trans r.roles.xe,
      (tr.off f zf.symm jf.symm).symm.trans r.roles.xf, ?_⟩
    intro k ke kf
    by_cases kj : k = j
    · rw [kj, tr.gain, r.zero]
      exact n.pos
    have := r.roles.small k ke kf
    by_cases kz : k = z
    · subst k
      have := tr.loss
      omega
    · rw [← tr.off k kz kj]
      exact this
  have excess : K c v b h < y b + y h := by
    rw [← r.pair]
    rcases r.side with jb | jh
    · subst j
      rw [tr.gain, ← tr.off h zh.symm n.bh.symm]
      omega
    · subst j
      rw [tr.gain, ← tr.off b zb.symm n.bh]
      omega
  have spare : y l < min (c l) t := by
    by_cases zl : z = l
    · subst z
      have := tr.loss
      have := r.hx.1 l
      have := r.roles.small l le lf
      omega
    have lj := (separated s (List.mem_cons_of_mem p je') r.tail).symm
    rw [← tr.off l (Ne.symm zl) lj]
    exact slack.resolve_left zl
  exact ⟨y, hy, reject s n rigid hy roles excess r.tail spare, transfer_agree tr mz mj⟩

theorem opposite (s : Setup c R d u v E p L) (n : Normal c R u v E p L a b h A t)
    (rigid : Rigid c R u v E p L a b h A t)
    (opts : Options (t + 1 < A) Q a f w j l φ) :
    Feasible c R x ∧ ∃ y, Feasible c R y ∧ vote c u v x ≠ vote c u v y ∧ Agree Q x y := by
  have yes := r.passing n
  have xe := r.roles.xe
  have xf := r.roles.xf
  have := n.cap
  refine ⟨r.hx, ?_⟩
  rcases opts with ⟨mf, fee, free⟩ | ⟨large, ma, free⟩ | ⟨mj, supply⟩
  · obtain ⟨k, mk, ke, kf, _, low, cap⟩ := r.receiver s n free
    obtain ⟨y, hy, fail, same⟩ := weaken (t := t) (u := u) r.hx r.roles.ef.symm
      (by omega) (by omega) (by rw [xe]; exact n.order)
      (fun i if' ie => r.roles.small i ie if') kf ke (low fee) (by omega) mf mk
    exact ⟨y, hy, fun eq => fail (vote_true.mp (eq.symm.trans yes)).1, same⟩
  · obtain ⟨k, mk, ke, kf, low, _, cap⟩ := r.receiver s n free
    have me : e ∉ Q := by rw [r.roles.fixed large]; exact ma
    obtain ⟨y, hy, fail, same⟩ := weaken (t := t + 1) (u := u) r.hx r.roles.ef
      (by omega) (by omega) (by omega) (fun i ie if' => Nat.le_succ_of_le (r.roles.small i ie if'))
      ke kf (by omega) cap me mk
    exact ⟨y, hy, fun eq => fail (vote_true.mp (eq.symm.trans yes)).1, same⟩
  · obtain ⟨y, hy, fail, same⟩ := r.spill s n rigid mj supply
    exact ⟨y, hy, fun eq => fail (vote_true.mp (eq.symm.trans yes)).2, same⟩

end Ready

#print axioms Ready.opposite

end Transfers.Batch.Delta
