import CompactSecond

/-!
# Exact decision and the two query lists

The residual mass and the concentration of the deficits are already
known from A. The only possible additional question is B when two
units remain or the unique middle column of the required capacity.
-/

namespace Transfers.Compact

variable {m a p H : Nat} {c x y z : Row m} {A W L Q : List (Fin m)}
  {B i j k w : Fin m}

theorem residual_agree (c : Row m) (same : Agree A x y) :
    residual c x A = residual c y A := by
  have eq (i) (hi : i ∈ A) : other c x i = other c y i :=
    congrArg (c i - ·) (same i hi)
  rw [residual, residual, List.map_congr_left eq]

private theorem test_preserved (same : Agree A x y)
    (atB : residual c x A = 2 → x B = y B)
    (atW : ∀ w ∈ W, c w = residual c x A → x w = y w)
    (yes : Test c x A W B) : Test c y A W B := by
  have eq := residual_agree c same
  unfold Test at yes ⊢
  rw [← eq]
  rcases yes with one | ⟨two,xb⟩ | ⟨w,hw,cap,xw,i,hi,deficit⟩
  · exact .inl one
  · exact .inr (.inl ⟨two, (atB two).symm.trans xb⟩)
  · refine .inr (.inr ⟨w, hw, cap, (atW w hw cap).symm.trans xw, i, hi, ?_⟩)
    rw [other, ← same i hi]
    exact deficit

theorem test_agree (same : Agree A x y)
    (atB : residual c x A = 2 → x B = y B)
    (atW : ∀ w ∈ W, c w = residual c x A → x w = y w) :
    Test c x A W B ↔ Test c y A W B := by
  have eq := residual_agree c same
  exact ⟨test_preserved same atB atW,
    test_preserved (fun i hi => (same i hi).symm)
      (fun two => (atB (eq.trans two)).symm)
      (fun w hw cap => (atW w hw (cap.trans eq.symm)).symm)⟩

namespace Family

variable (f : Family c a p H A W B L)
include f

theorem classified : Classified c a p H A W B := by
  intro x hx
  rw [decision, voteN_true, PassN]
  constructor
  · rintro ⟨first, second⟩
    by_cases one : residual c x A = 1
    · exact .inl one
    have large : 2 ≤ residual c x A := by unfold residual at *; omega
    obtain ⟨i,mi,full⟩ := f.sole hx first
    rcases (f.member i).resolve_left mi with hw | rfl | hl
    · obtain ⟨eq,deficit⟩ := f.concentration hx hw full large second
      exact .inr (.inr ⟨i,hw,eq,full,deficit⟩)
    · have le := hx.1 i
      rw [f.cb] at le
      exact .inr (.inl ⟨by omega,by omega⟩)
    · have le := hx.1 i
      rw [f.cl i hl] at le
      omega
  · intro test
    have outside := f.residual_sum hx
    rcases test with one | ⟨two,xb⟩ | ⟨w,hw,eq,xw,i,hi,d⟩
    · exact ⟨f.residual_one hx one, f.middle_intact hx (by omega)⟩
    · have mb : B ∉ A := fun hb => f.ab hb rfl
      exact ⟨(f.occupies hx mb (xb.trans two.symm)).1, f.middle_intact hx (by omega)⟩
    · have mw : w ∉ A := fun ha => f.aw ha hw
      exact ⟨(f.occupies hx mw xw).1, f.replacement hx hw xw eq hi d⟩

theorem classify (hx : Feasible c (totalX a H) x) :
    decision c a p H W x = true ↔ Test c x A W B := f.classified x hx

theorem fixed_list : Sufficient c (totalX a H) (decision c a p H W) (B :: (A ++ W)) := by
  intro x y hx hy same
  rw [Bool.eq_iff_iff, f.classify hx, f.classify hy]
  exact test_agree (fun i hi => same i (by simp [hi]))
    (fun _ => same B List.mem_cons_self) (fun w hw _ => same w (by simp [hw]))

private theorem select (x : Row m) :
    ∃ i, (residual c x A = 2 → i = B) ∧
      ∀ w ∈ W, c w = residual c x A → i = w := by
  by_cases found : ∃ i ∈ W, c i = residual c x A
  · obtain ⟨i,hi,eq⟩ := found
    have := (f.cw i hi).1
    exact ⟨i, fun _ => by omega, fun w hw cap => f.inj i hi w hw (eq.trans cap.symm)⟩
  exact ⟨B, fun _ => rfl, fun w hw cap => False.elim (found ⟨w,hw,cap⟩)⟩

theorem two_batch : TwoBatchAtMost c (totalX a H) (decision c a p H W) a := by
  apply two_batch_iff.mpr
  refine ⟨A, ?_⟩
  intro x _
  obtain ⟨i,atB,atW⟩ := f.select x
  refine ⟨[i], Nat.le_of_eq f.la, ?_⟩
  intro y z hy hz ay az same
  have eq := same i List.mem_cons_self
  have res := residual_agree c ay
  rw [Bool.eq_iff_iff, f.classify hy, f.classify hz]
  apply test_agree (fun j hj => (ay j hj).trans (az j hj).symm)
  · intro two
    rw [← atB (res.symm.trans two)]
    exact eq
  · intro w hw cap
    rw [← atW w hw (cap.trans res)]
    exact eq

end Family

#print axioms Family.classify
#print axioms Family.fixed_list
#print axioms Family.two_batch

end Transfers.Compact
