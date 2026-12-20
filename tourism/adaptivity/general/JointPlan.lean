import JointChange
import PlayDefs

/-!
# The common reply rule for joint failure

Two places are reserved for the end of the play. A block K of companions
can be assigned to new places, provided each has value s. The other
answers in L have value at most s. After the last pair has been fixed,
one more transfer away from every queried column can still change the
answer for all outside lists shorter than the requested extra depth.
-/

namespace Transfers.Joint

variable {m : Nat} {c x y z r : Row m} {R s h k d e b t C : Nat} {u v : Int}
  {A H B D X Y : List (Fin m)} {p q : Fin m} {K L : List Nat}

/-- Positive room in both exclusive sets permits committing to the
failing endpoint. Slack at the threshold permits the passing endpoint. -/
def Extra (c z : Row m) (A H : List (Fin m)) (s e : Nat) : Prop :=
  (∀ Q : List (Fin m), Q.length < e →
    (∃ a ∈ A, a ∉ H ∧ a ∉ Q ∧ z a < c a) ∧ (∃ w ∈ H, w ∉ A ∧ w ∉ Q ∧ 0 < z w)) ∨
  (∀ Q : List (Fin m), Q.length < e →
    (∃ a ∈ A, a ∉ H ∧ a ∉ Q ∧ s < z a) ∧ (∃ w ∈ H, w ∉ A ∧ w ∉ Q ∧ z w < s ∧ s ≤ c w))

/-- Fixed companions in A and H, variable positions in B, two values
t and b reserved. The donor position has capacity at least C. -/
structure Plan (c z : Row m) (R h k : Nat) (u v : Int)
    (A H B : List (Fin m)) (K L : List Nat) (s t b C e : Nat) : Prop where
  hz : Feasible c R z
  nd : B.Nodup
  na : A.Nodup
  nh : H.Nodup
  avoidA : ∀ a ∈ A, a ∉ B
  avoidH : ∀ w ∈ H, w ∉ B
  len : B.length = (K ++ L).length + 2
  lenA : K.length + A.length + 1 = h
  lenH : H.length + 1 = k
  sum : (B.map z).sum = t + b + (K ++ L).sum
  cap : (↑(t + (K.sum + (A.map z).sum)) : Int) = u
  cap' : v ≤ (↑(C - b + (H.map (other c z)).sum) : Int)
  positive : 0 < b
  donor : b ≤ s
  low : s ≤ t
  floor : ∀ a ∈ A, s ≤ z a
  outside : ∀ a, a ∉ A → a ∉ B → z a ≤ s
  ties : ∀ n ∈ K, n = s
  small : ∀ n ∈ L, n ≤ s
  fit : ∀ a ∈ B, s ≤ c a
  order : ∀ p ∈ B, ∀ q ∈ B, p ≠ q →
    (t + 1 ≤ c p ∧ C ≤ c q) ∨ (t + 1 ≤ c q ∧ C ≤ c p)
  extra : Extra c z A H s e

private theorem terminal (extra : Extra c z A H s e)
    (hx : Feasible c R x) (hy : Feasible c R y)
    (away : ∀ a, a ≠ p → a ≠ q → x a = r a ∧ y a = r a)
    (nx : X.Nodup) (lx : X.length = h) (ny : Y.Nodup) (ly : Y.length = k)
    (cx : (↑(X.map x).sum : Int) = u)
    (cy : v ≤ (↑(Y.map (other c x)).sum : Int))
    (inc : (↑(X.map y).sum : Int) = u + 1) (yes : voteN c h k u v y = true)
    (high : ∀ a ∈ X, s ≤ x a ∧ s ≤ y a)
    (low : ∀ a, a ∉ X → x a ≤ s ∧ y a ≤ s)
    (fx : ∀ a ∈ A, a ∉ H → a ∈ X ∧ a ∉ Y ∧ a ∉ B ∧ x a = z a ∧ y a = z a)
    (fy : ∀ w ∈ H, w ∉ A → w ∉ X ∧ w ∈ Y ∧ w ∉ B ∧ x w = z w ∧ y w = z w) :
    ForkN c R (voteN c h k u v) B e r p q := by
  have no := below_top nx lx (Int.le_of_eq cx)
    (fun a ha => (high a ha).1) (fun a ha => (low a ha).1)
  have notyes : voteN c h k u v x ≠ true := fun e => no (voteN_true.mp e).1
  have diff : voteN c h k u v x ≠ voteN c h k u v y :=
    fun e => notyes (e.trans yes)
  rcases extra with rich | sparse
  · refine ⟨y, x, hy, hx, diff.symm, fun a ap aq => (away a ap aq).symm, ?_⟩
    intro Q short
    obtain ⟨⟨a, ha, ah, aq, room⟩, ⟨w, hw, wa, wq, pos⟩⟩ := rich Q short
    obtain ⟨ax, ay, ab, ea, _⟩ := fx a ha ah
    obtain ⟨wx, wy, wb, ew, _⟩ := fy w hw wa
    obtain ⟨j, hj, good, sb, sq⟩ := gain_both hx nx lx ny ly cx cy ax ay wx wy
      (by rw [ea]; exact room) (by rw [ew]; exact pos) ab wb aq wq
    exact ⟨j, hj, fun e => notyes (e.symm.trans good), sb, sq⟩
  · refine ⟨x, y, hx, hy, diff, away, ?_⟩
    intro Q short
    obtain ⟨⟨a, ha, ah, aq, big⟩, ⟨w, hw, wa, wq, little, space⟩⟩ := sparse Q short
    obtain ⟨ax, _, ab, _, ea⟩ := fx a ha ah
    obtain ⟨wx, _, wb, _, ew⟩ := fy w hw wa
    obtain ⟨j, hj, bad, sb, sq⟩ := lower_first hy nx lx inc
      (fun a ha => (high a ha).2) (fun a ha => (low a ha).2)
      ax wx (by rw [ea]; exact big) (by rw [ew]; exact little) space ab wb aq wq
    exact ⟨j, hj, fun e => bad (voteN_true.mp (e.trans yes)).1, sb, sq⟩

private theorem finish (plan : Plan c z R h k u v A H B K L s t b C e)
    (perm : (p :: q :: D).Perm B) (values : (D.map r).Perm (K ++ L))
    (off : ∀ a, a ∉ B → r a = z a) (cp : t + 1 ≤ c p) (cq : C ≤ c q) :
    ForkN c R (voteN c h k u v) B e r p q := by
  have mp := perm.mem_iff.mp List.mem_cons_self
  have mq := perm.mem_iff.mp (List.mem_cons_of_mem p List.mem_cons_self)
  have md : ∀ a ∈ D, a ∈ B := fun a ha => perm.mem_iff.mp (by simp [ha])
  have nd := perm.nodup_iff.mpr plan.nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at nd
  have low : ∀ a ∈ D, r a ≤ s := by
    intro a ha
    have rv := values.mem_iff.mp (List.mem_map_of_mem (f := r) ha)
    rcases List.mem_append.mp rv with hk | hl
    · exact Nat.le_of_eq (plan.ties _ hk)
    · exact plan.small _ hl
  have fit : ∀ a ∈ D, r a ≤ c a :=
    fun a ha => Nat.le_trans (low a ha) (plan.fit a (md a ha))
  have total : (B.map z).sum = t + b + (D.map r).sum := by
    rw [values.sum_nat, plan.sum]
  have bq := Nat.le_trans plan.donor (plan.fit q mq)
  have positive := plan.positive
  obtain ⟨x, hx, xp, xq, xo⟩ := fill_pair plan.hz plan.nd perm off fit
    (Nat.le_of_succ_le cp) bq total
  obtain ⟨y, hy, yp, yq, yo⟩ := fill_pair plan.hz plan.nd perm off fit
    cp (t := b - 1) (Nat.le_trans (Nat.sub_le ..) bq) (by omega)
  have fixed : ∀ a, a ∉ B → a ≠ p ∧ a ≠ q ∧ x a = z a ∧ y a = z a := by
    intro a ha
    have ap : a ≠ p := fun e => ha (e ▸ mp)
    have aq : a ≠ q := fun e => ha (e ▸ mq)
    exact ⟨ap, aq, (xo a ap aq).trans (off a ha), (yo a ap aq).trans (off a ha)⟩
  obtain ⟨J, M, jperm, jvalues, _⟩ := split_values values
  have mj : ∀ a ∈ J, a ∈ D :=
    fun a ha => jperm.mem_iff.mp (List.mem_append.mpr (.inl ha))
  have nj := (List.nodup_append.mp (jperm.nodup_iff.mpr nd.2.2)).1
  have dis : ∀ a, a ∉ B → a ∉ J := fun a ha e => ha (md a (mj a e))
  have jfixed : ∀ a ∈ J, x a = r a ∧ y a = r a ∧ r a = s := by
    intro a ha
    have ad := mj a ha
    have ap : a ≠ p := fun e => nd.1.2 (e ▸ ad)
    have aq : a ≠ q := fun e => nd.2.1 (e ▸ ad)
    exact ⟨xo a ap aq, yo a ap aq, plan.ties _ (jvalues ▸ List.mem_map_of_mem ha)⟩
  have jx : J.map x = K :=
    (List.map_congr_left (fun a ha => (jfixed a ha).1)).trans jvalues
  have jy : J.map y = K :=
    (List.map_congr_left (fun a ha => (jfixed a ha).2.1)).trans jvalues
  have xa : A.map x = A.map z :=
    List.map_congr_left (fun a ha => (fixed a (plan.avoidA a ha)).2.2.1)
  have ya : A.map y = A.map z :=
    List.map_congr_left (fun a ha => (fixed a (plan.avoidA a ha)).2.2.2)
  have xh : H.map (other c x) = H.map (other c z) :=
    List.map_congr_left (fun a ha => congrArg (c a - ·) (fixed a (plan.avoidH a ha)).2.2.1)
  have yh : H.map (other c y) = H.map (other c z) :=
    List.map_congr_left (fun a ha => congrArg (c a - ·) (fixed a (plan.avoidH a ha)).2.2.2)
  let X := p :: (J ++ A)
  let Y := q :: H
  have nx : X.Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨nj, plan.na, ?_⟩⟩
    · intro hp
      rcases List.mem_append.mp hp with e | e
      · exact nd.1.2 (mj p e)
      · exact plan.avoidA p e mp
    · intro a ha w hw eq
      exact dis w (plan.avoidA w hw) (eq ▸ ha)
  have lx : X.length = h := by
    have lj := congrArg List.length jvalues
    rw [List.length_map] at lj
    simpa only [X, List.length_cons, List.length_append, lj] using plan.lenA
  have ny : Y.Nodup := List.nodup_cons.mpr ⟨fun e => plan.avoidH q e mq, plan.nh⟩
  have ly : Y.length = k := plan.lenH
  have cx : (↑(X.map x).sum : Int) = u := by
    simpa only [X, List.map_cons, List.map_append, List.sum_cons, List.sum_append,
      xp, jx, xa] using plan.cap
  have inc : (↑(X.map y).sum : Int) = u + 1 := by
    simp only [X, List.map_cons, List.map_append, List.sum_cons, List.sum_append, yp, jy, ya]
    have := plan.cap
    omega
  have cy : v ≤ (↑(Y.map (other c x)).sum : Int) := by
    simp only [Y, List.map_cons, List.sum_cons, xh]
    have := plan.cap'
    unfold other at this ⊢
    omega
  have yes : voteN c h k u v y = true := by
    refine voteN_true.mpr ⟨⟨X, nx, lx, by omega⟩, ⟨Y, ny, ly, ?_⟩⟩
    simp only [Y, List.map_cons, List.sum_cons, yh]
    have := plan.cap'
    unfold other at this ⊢
    omega
  apply terminal plan.extra hx hy (fun a ap aq => ⟨xo a ap aq, yo a ap aq⟩) nx lx ny ly cx cy inc yes
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [xp, yp]
      exact ⟨plan.low, Nat.le_succ_of_le plan.low⟩
    rcases List.mem_append.mp ha with hj | aa
    · obtain ⟨ex, ey, er⟩ := jfixed a hj
      rw [ex, ey, er]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    obtain ⟨_, _, ex, ey⟩ := fixed a (plan.avoidA a aa)
    rw [ex, ey]
    exact ⟨plan.floor a aa, plan.floor a aa⟩
  · intro a ha
    simp only [X, List.mem_cons, List.mem_append, not_or] at ha
    by_cases aq : a = q
    · rw [aq, xq, yq]
      exact ⟨plan.donor, Nat.le_trans (Nat.sub_le ..) plan.donor⟩
    rw [xo a ha.1 aq, yo a ha.1 aq]
    by_cases ad : a ∈ D
    · exact ⟨low a ad, low a ad⟩
    have miss : a ∉ B := by
      rw [← perm.mem_iff]
      simp [ha.1, aq, ad]
    rw [off a miss]
    exact ⟨plan.outside a ha.2.2 miss, plan.outside a ha.2.2 miss⟩
  · intro a ha miss
    have ab := plan.avoidA a ha
    obtain ⟨_, aq, ex, ey⟩ := fixed a ab
    exact ⟨by simp [X, ha], by simp [Y, aq, miss], ab, ex, ey⟩
  · intro a ha miss
    have ab := plan.avoidH a ha
    obtain ⟨ap, _, ex, ey⟩ := fixed a ab
    exact ⟨by simp [X, ap, miss, dis a ab], by simp [Y, ha], ab, ex, ey⟩

theorem Plan.complete (plan : Plan c z R h k u v A H B K L s t b C e)
    (perm : (p :: q :: D).Perm B) (values : (D.map r).Perm (K ++ L))
    (off : ∀ a, a ∉ B → r a = z a) :
    ForkN c R (voteN c h k u v) B e r p q := by
  have mp := perm.mem_iff.mp List.mem_cons_self
  have mq := perm.mem_iff.mp (List.mem_cons_of_mem p List.mem_cons_self)
  have pq : p ≠ q := fun e =>
    (List.nodup_cons.mp (perm.nodup_iff.mpr plan.nd)).1 (by simp [e])
  rcases plan.order p mp q mq pq with hit | swap
  · exact finish plan perm values off hit.1 hit.2
  · obtain ⟨x, y, hx, hy, ne, outside, rest⟩ := finish plan
      ((List.Perm.swap p q D).trans perm) values off swap.1 swap.2
    exact ⟨x, y, hx, hy, ne, fun a ap aq => outside a aq ap, rest⟩

#print axioms Plan.complete

end Transfers.Joint
