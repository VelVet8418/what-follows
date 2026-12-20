import PairTools

/-!
# One row already passes

This file treats a position with two unasked places left. The answers in
the other variable columns are a permutation of the prescribed list plus
one last value. The last value may be the special answer at the donor.
-/

namespace Transfers.Solo

variable {m : Nat}

/-- B consists of possible recipients. The donor j is handled separately.
    If the companion joins B, its value is the first answer there. -/
structure Plan (c z : Row m) (i j a p q : Fin m) (B : List (Fin m))
    (L : List Nat) (last : Nat) (bonus : Bool) : Prop where
  nd : B.Nodup
  inc : i ∈ B
  mj : j ∉ B
  mp : p ∉ B
  mq : q ∉ B
  room : ∀ k ∈ B, z i + 1 ≤ c k
  len : B.length = L.length + 2
  sum : (B.map z).sum = z i + L.sum + last
  bound : last ≤ min (z i) (z a)
  companion :
    (a ∉ B ∧ ∀ n ∈ L, n ≤ min (z i) (z a)) ∨
    (a ∈ B ∧ z a ≤ z i + 1 ∧
      ∃ K, L = z a :: K ∧ ∀ n ∈ K, n ≤ min (z i) (z a))
  extra : bonus = true → a ∉ B ∧ z i + 2 ≤ z a ∧
    p ≠ a ∧ p ≠ j ∧ z i + 1 ≤ c p

variable {c z r : Row m} {i j a p q g h : Fin m}
variable {R last b e : Nat} {u v : Int} {B E U : List (Fin m)}
variable {L : List Nat} {bonus : Bool}

/-- Select the occurrence that plays the companion, even with ties. -/
private theorem select_value {s w : Nat} {K : List Nat}
    (perm : (U.map r).Perm (w :: K)) (small : ∀ n ∈ K, n ≤ s) :
    ∃ t ∈ U, r t = w ∧ ∀ k ∈ U, k ≠ t → r k ≤ s := by
  obtain ⟨t, ht, eq⟩ := List.mem_map.mp (perm.mem_iff.mpr List.mem_cons_self)
  refine ⟨t, ht, eq, ?_⟩
  have rest := ((List.perm_cons_erase ht).map r).symm.trans perm
  rw [List.map_cons, eq] at rest
  intro k hk kt
  exact small _ (rest.cons_inv.mem_iff.mp (List.mem_map.mpr
    ⟨k, (List.mem_erase_of_ne kt).mpr hk, rfl⟩))

/-- Locate the fixed or reassigned companion and control all remaining values. -/
private theorem anchor (jump : Jump c R u E z i j a)
    (plan : Plan c z i j a p q B L last bonus)
    (perm : (g :: h :: U).Perm (j :: B)) (vals : (U.map r).Perm (e :: L))
    (off : ∀ k, k ∉ j :: B → r k = z k) (he : e ≤ min (z i) (z a)) :
    ∃ t, t ≠ g ∧ t ≠ h ∧ r t = z a ∧ (a ∉ B → t = a) ∧
      (∀ k, k ≠ g → k ≠ h → k ≠ t → r k ≤ min (z i) (z a)) ∧
      (∀ k ∈ U, r k ≤ z i + 1) := by
  have nd := perm.nodup_iff.mpr (List.nodup_cons.mpr ⟨plan.mj, plan.nd⟩)
  simp only [List.nodup_cons, List.mem_cons, not_or] at nd
  have outside (k : Fin m) (kg : k ≠ g) (kh : k ≠ h) (ku : k ∉ U) (ka : k ≠ a) :
      r k ≤ min (z i) (z a) := by
    have hn : k ∉ j :: B := by rw [← perm.mem_iff]; simp [kg, kh, ku]
    have ki : k ≠ i := by
      intro eq
      subst k
      exact hn (List.mem_cons_of_mem _ plan.inc)
    rw [off k hn]
    exact jump.small k ki ka
  rcases plan.companion with ⟨ha, low⟩ | ⟨ha, fits, K, rfl, low⟩
  · have away : a ∉ j :: B := by simp [jump.aj, ha]
    have ha' := away
    rw [← perm.mem_iff, List.mem_cons, List.mem_cons, not_or, not_or] at ha'
    have cap (k : Fin m) (hk : k ∈ U) : r k ≤ min (z i) (z a) := by
      rcases List.mem_cons.mp (vals.mem_iff.mp (List.mem_map.mpr ⟨k, hk, rfl⟩)) with eq | hL
      · exact eq.symm ▸ he
      · exact low _ hL
    refine ⟨a, ha'.1, ha'.2.1, off a away, fun _ => rfl, ?_, ?_⟩
    · intro k kg kh ka
      by_cases hk : k ∈ U
      · exact cap k hk
      · exact outside k kg kh hk ka
    · intro k hk
      have := cap k hk
      omega
  · have ordered := vals.trans (List.Perm.swap (z a) e K)
    obtain ⟨t, ht, eq, small⟩ := select_value ordered (s := min (z i) (z a)) (by
      intro n hn
      rcases List.mem_cons.mp hn with rfl | hk
      · exact he
      · exact low n hk)
    have tg : t ≠ g := fun eq => nd.1.2 (eq ▸ ht)
    have th : t ≠ h := fun eq => nd.2.1 (eq ▸ ht)
    refine ⟨t, tg, th, eq, fun hn => False.elim (hn ha), ?_, ?_⟩
    · intro k kg kh kt
      by_cases hk : k ∈ U
      · exact small k hk kt
      · apply outside k kg kh hk
        intro e'
        subst k
        exact hk (by simpa [kg, kh] using perm.mem_iff.mpr (List.mem_cons_of_mem j ha))
    · intro k hk
      by_cases kt : k = t
      · subst k
        omega
      · have := small k hk kt
        omega

/-- With a large companion, a transfer entirely outside the variable set
    changes a passing row to a failing row. -/
private theorem restore {y : Row m} (jump : Jump c R u E z i j a)
    (plan : Plan c z i j a p q B L last bonus) (extra : bonus = true)
    (hy : Feasible c R y) (hg : g ∈ B)
    (yg : y g = z i + 1) (ya : y a = z a)
    (small : ∀ k, k ≠ g → k ≠ a → y k ≤ z i) :
    ∃ w, Feasible c R w ∧ ¬ Above w u ∧ Agree (j :: B) w y := by
  obtain ⟨ha, big, pa, pj, room⟩ := plan.extra extra
  have pg : p ≠ g := fun e => plan.mp (e.symm ▸ hg)
  have ag : a ≠ g := fun e => ha (e.symm ▸ hg)
  have yp := small p pg pa
  have nd : [a, p].Nodup := by simp [Ne.symm pa]
  obtain ⟨w, hw, wa, wp, away⟩ := fill_pair (r := y) (s := z a - 1) (t := y p + 1)
    hy nd (List.Perm.refl [a, p]) (fun _ _ => rfl) (by simp)
    (by have := hy.1 a; omega) (by omega) (by simp; omega)
  have wg : w g = z i + 1 := (away g ag.symm pg.symm).trans yg
  refine ⟨w, hw, below_pair ag ?_ ?_, ?_⟩
  · have := jump.cap
    omega
  · intro k kg ka
    by_cases kp : k = p
    · subst k
      omega
    · rw [away k ka kp]
      have := small k kg ka
      omega
  · intro k hk
    apply away
    · intro eq
      subst k
      simp [jump.aj, ha] at hk
    · intro eq
      subst k
      simp [pj, plan.mp] at hk

/-- The two possible completions use (z i, b) and (z i + 1, b - 1).
    The already issued answers include one extra value e alongside L. -/
theorem finish (jump : Jump c R u E z i j a) (otherPass : Other c z v i p q)
    (plan : Plan c z i j a p q B L last bonus)
    (perm : (g :: h :: U).Perm (j :: B)) (vals : (U.map r).Perm (e :: L))
    (off : ∀ k, k ∉ j :: B → r k = z k) (rj : r j ≤ z j)
    (hg : g ∈ B) (hj : h = j → b ≤ z j)
    (pos : 0 < b) (hb : b ≤ min (z i) (z a)) (he : e ≤ min (z i) (z a))
    (bal : b + e = z j + last) :
    Fork c R (vote c u v) (j :: B) bonus r g h := by
  obtain ⟨t, tg, th, rt, fixed, low, upper⟩ := anchor jump plan perm vals off he
  have nd := List.nodup_cons.mpr ⟨plan.mj, plan.nd⟩
  have hu : ∀ k ∈ U, k ∈ j :: B := by
    intro k hk
    exact perm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk))
  have hset : h ∈ j :: B :=
    perm.mem_iff.mp (List.mem_cons_of_mem _ List.mem_cons_self)
  have fit : ∀ k ∈ U, r k ≤ c k := by
    intro k hk
    rcases List.mem_cons.mp (hu k hk) with rfl | hB
    · exact Nat.le_trans rj (jump.hz.1 k)
    · exact Nat.le_trans (upper k hk) (plan.room k hB)
  have hfit : b ≤ c h := by
    rcases List.mem_cons.mp hset with eq | hm
    · rw [eq]
      exact Nat.le_trans (hj eq) (jump.hz.1 j)
    · have := plan.room h hm
      omega
  have room := plan.room g hg
  have sum : ((j :: B).map z).sum = z i + b + (U.map r).sum := by
    rw [List.map_cons, List.sum_cons, vals.sum_nat, List.sum_cons, plan.sum]
    omega
  obtain ⟨x, hx, xg, xh, rx⟩ := fill_pair jump.hz nd perm off fit (by omega) hfit sum
  obtain ⟨y, hy, yg, yh, ry⟩ := fill_pair (s := z i + 1) (t := b - 1)
    jump.hz nd perm off fit room (by omega) (by omega)
  have xt := (rx t tg th).trans rt
  have yt := (ry t tg th).trans rt
  have nx : ¬ Above x u := by
    apply below_pair tg
    · have := jump.cap
      omega
    · intro k kg kt
      by_cases kh : k = h
      · subst k
        omega
      · rw [rx k kg kh, xg, xt]
        exact low k kg kh kt
  have lowY : ∀ k, k ∉ B → y k ≤ z k := by
    intro k hk
    have kg : k ≠ g := fun eq => hk (eq.symm ▸ hg)
    by_cases kh : k = h
    · subst k
      have eq := (List.mem_cons.mp hset).resolve_right hk
      have := hj eq
      rw [yh, eq]
      omega
    · rw [ry k kg kh]
      by_cases kj : k = j
      · subst k
        exact rj
      · exact Nat.le_of_eq (off k (by simp [kj, hk]))
  have py : vote c u v y = true := by
    apply vote_true.mpr
    constructor
    · refine ⟨g, t, tg.symm, ?_⟩
      have := jump.cap
      omega
    · refine ⟨p, q, otherPass.pq, ?_⟩
      have := lowY p plan.mp
      have := lowY q plan.mq
      have pass := otherPass.pass
      unfold other at pass ⊢
      omega
  refine ⟨x, y, hx, hy, ?_, fun k kg kh => ⟨rx k kg kh, ry k kg kh⟩, ?_⟩
  · exact fun eq => nx (vote_true.mp (eq.trans py)).1
  · intro extra
    have ta := fixed (plan.extra extra).1
    subst t
    have small (k : Fin m) (kg : k ≠ g) (ka : k ≠ a) : y k ≤ z i := by
      by_cases kh : k = h
      · subst k
        omega
      · rw [ry k kg kh]
        have := low k kg kh ka
        omega
    obtain ⟨w, hw, nw, same⟩ := restore jump plan extra hy hg yg yt small
    exact ⟨w, hw, fun eq => nw (vote_true.mp (eq.trans py)).1, same⟩

#print axioms finish

end Transfers.Solo
