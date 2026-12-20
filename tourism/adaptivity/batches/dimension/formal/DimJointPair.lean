import DimSlots

/-!
# Recording the last free position in a joint plan

The assembly follows JointPlan. We retain the raised position and the
new first witness after commitment, allowing another move within the
block if its final position is unobserved.
-/

namespace Transfers.Dimension

open Joint

variable {m : Nat} {c x y z r : Row m} {R s h k e b t C : Nat} {u v : Int}
  {A H B D X Y : List (Fin m)} {p q : Fin m} {K L : List Nat}

structure EndPair (c z r x y : Row m) (R h k : Nat) (u v : Int)
    (A B X : List (Fin m)) (p q : Fin m) (s t b : Nat) : Prop where
  hx : Feasible c R x
  hy : Feasible c R y
  no : voteN c h k u v x ≠ true
  yes : voteN c h k u v y = true
  off : ∀ a, a ≠ p → a ≠ q → x a = r a ∧ y a = r a
  cut : One.Cut y h s (u+1) X
  high : y p = t+1
  low : y q = b-1
  role : p ∈ X
  keep : A ⊆ X
  sep : ∀ a, a ∉ A → a ∉ B → a ∉ X
  fixed : ∀ a, a ∉ B → y a = z a

theorem end_pair (plan : Plan c z R h k u v A H B K L s t b C e)
    (perm : (p :: q :: D).Perm B) (values : (D.map r).Perm (K ++ L))
    (off : ∀ a, a ∉ B → r a = z a) (cp : t + 1 ≤ c p) (cq : C ≤ c q) :
    ∃ x y X, EndPair c z r x y R h k u v A B X p q s t b := by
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
  have yes : voteN c h k u v y = true := by
    refine voteN_true.mpr ⟨⟨X, nx, lx, by omega⟩, ⟨Y, ny, ly, ?_⟩⟩
    simp only [Y, List.map_cons, List.sum_cons, yh]
    have := plan.cap'
    unfold other at this ⊢
    omega
  have hp : ∀ a ∈ X, s ≤ x a ∧ s ≤ y a := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [xp, yp]
      exact ⟨plan.low, Nat.le_succ_of_le plan.low⟩
    rcases List.mem_append.mp ha with hj | aa
    · obtain ⟨ex, ey, er⟩ := jfixed a hj
      exact ⟨Nat.le_of_eq (ex.trans er).symm, Nat.le_of_eq (ey.trans er).symm⟩
    obtain ⟨_, _, ex, ey⟩ := fixed a (plan.avoidA a aa)
    rw [ex, ey]
    exact ⟨plan.floor a aa, plan.floor a aa⟩
  have lp : ∀ a, a ∉ X → x a ≤ s ∧ y a ≤ s := by
    intro a ha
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
  have no := below_top nx lx (Int.le_of_eq cx)
    (fun a ha => (hp a ha).1) (fun a ha => (lp a ha).1)
  refine ⟨x,y,X,hx,hy,(fun h => no (voteN_true.mp h).1),yes,
    (fun a ap aq => ⟨xo a ap aq,yo a ap aq⟩),
    ⟨nx,lx,inc,(fun a ha => (hp a ha).2),(fun a ha => (lp a ha).2)⟩,
    yp,yq,List.mem_cons_self,(fun {_} ha => by simp [X,ha]),?_,
    fun a ha => (fixed a ha).2.2.2⟩
  intro a na nb
  exact fun hx => (List.mem_cons.mp hx).elim (fun eq => nb (eq ▸ mp))
    (fun j => (List.mem_append.mp j).elim (dis a nb) na)

end Transfers.Dimension
