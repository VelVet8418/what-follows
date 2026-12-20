import DimSparse

/-!
# A small endpoint for strict joint failure

In the absence of an outside column, both endpoints themselves are
available for the last move. Otherwise use the three-column rotation
from SmallEndpoint and retain the positive entry at the fixed column.
-/

namespace Transfers.Dimension

variable {m : Nat} {c z x : Row m} {R h k d s t : Nat} {u v : Int}
  {E A H G U W : List (Fin m)} {i j g : Fin m}

theorem threshold_three (st : Arena c z R h k d u v E i j A s)
    (tiny : c i < t) : 3 ≤ t := by
  have := st.jump.small j st.frame.ij.symm st.jump.mj
  have := st.jump.pos
  have := st.jump.low
  have := st.jump.room
  omega

/-- The passing transfer raises the second peak to v+1. All positions
outside that peak are now at most t-1. A hidden donor in W and a hidden
recipient in U can restore the cap without altering any queried cell. -/
theorem no_spare_budget (lim : Budget c R h k d u v) (st : Arena c z R h k d u v E i j A s)
    (cy : Cross c (other c z) k v j i H t) (parts : Parts E A H [] U W)
    (tiny : c i < t) (low : ∀ a ∈ U, other c z a ≤ 1) : False := by
  have rev := flip_budget lim st cy
  have three := threshold_three st tiny
  have pos := cy.pos
  have ij := st.frame.ij
  obtain ⟨r, hr, rj, ri, off⟩ := fill_pair (B := [j, i]) (r := other c z)
    (s := other c z j + 1) (t := other c z i - 1) rev.hz (by simp [ij.symm])
    (List.Perm.refl _) (fun _ _ => rfl) (by simp) cy.room
    (Nat.le_trans (Nat.sub_le ..) (rev.hz.1 i)) (by simp; omega)
  have unchanged (a) (ha : a ∈ E) : r a = other c z a :=
    off a (fun e => st.frame.mj (e ▸ ha)) (fun e => st.frame.mi (e ▸ ha))
  have fixed (a) (ha : a ∈ H) : r a = other c z a :=
    off a (fun e => cy.mi (e ▸ ha)) (fun e => cy.mj (e ▸ ha))
  have nd : (j :: H).Nodup := List.nodup_cons.mpr ⟨cy.mi, cy.nd⟩
  have len : (j :: H).length = k := cy.len
  have inc : (↑((j :: H).map r).sum : Int) = v + 1 := by
    rw [List.map_cons, List.sum_cons, List.map_congr_left fixed]
    have := cy.cap
    omega
  have yes : voteN c k h v u r = true := by
    apply voteN_true.mpr
    refine ⟨⟨j :: H, nd, len, by omega⟩,
      ⟨i :: A, List.nodup_cons.mpr ⟨st.jump.mi, st.jump.nd⟩, st.jump.len, ?_⟩⟩
    have same : A.map (other c r) = A.map z := by
      apply List.map_congr_left
      intro a ha
      have eq := off a (fun e => st.jump.mj (e ▸ ha)) (fun e => st.jump.mi (e ▸ ha))
      exact (congrArg (c a - ·) eq).trans (congrFun (other_other st.hz) a)
    rw [List.map_cons, List.sum_cons, same]
    have := st.jump.cap
    unfold other at ri pos ⊢
    omega
  have inside : ∀ a ∈ j :: H, t ≤ r a := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hA
    · have := cy.low
      omega
    · rw [fixed a hA]
      exact cy.high a hA
  have outside : ∀ a, a ∉ j :: H → r a ≤ t - 1 := by
    intro a ha
    rw [List.mem_cons, not_or] at ha
    by_cases ae : a ∈ E
    · have aa : a ∈ A := Decidable.byContradiction fun miss =>
        List.not_mem_nil ((parts.g a).mpr ⟨ae, miss, ha.2⟩)
      have := low a ((parts.u a).mpr ⟨ae, aa, ha.2⟩)
      rw [unchanged a ae]
      omega
    · have ca : c a ≤ c i := by
        by_cases ai : a = i
        · exact Nat.le_of_eq (congrArg c ai)
        · exact (st.frame.tail a ae ai ha.1).1
      have := hr.1 a
      omega
  obtain ⟨su,sw⟩ := joint_count st cy parts
  simp only [List.length_nil,Nat.zero_add] at su sw
  have nu : (i :: U).Nodup := List.nodup_cons.mpr
    ⟨fun e => st.frame.mi ((parts.u i).mp e).1,parts.nu⟩
  have nw : (j :: W).Nodup := List.nodup_cons.mpr
    ⟨fun e => st.frame.mj ((parts.w j).mp e).1,parts.nw⟩
  have cut : One.Cut r k (t-1) (v+1) (j :: H) :=
    ⟨nd,len,inc,fun a ha => Nat.le_trans (Nat.sub_le ..) (inside a ha),outside⟩
  apply obstruction rev.ok (fun _ a => r a)
  intro Q _ bound
  apply drop_at_cut hr cut yes (fun _ _ _ _ => rfl)
  · obtain ⟨w,hw,wq⟩ := untouched (Q := Q) nw (by rw [List.length_cons]; omega)
    have win : w ∈ j :: H := by
      rcases List.mem_cons.mp hw with rfl | h
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ ((parts.w w).mp h).2.2
    have := inside w win
    exact ⟨w,win,wq,by omega⟩
  obtain ⟨a,ha,aq⟩ := untouched (Q := Q) nu (by rw [List.length_cons]; omega)
  rcases List.mem_cons.mp ha with eq | ha
  · subst a
    have := rev.hz.1 i
    exact ⟨i,by simp [ij,cy.mj],aq,by omega,by omega⟩
  obtain ⟨ae,_,ah⟩ := (parts.u a).mp ha
  have aj : a ≠ j := fun e => st.frame.mj (e ▸ ae)
  have little := low a ha
  rw [← unchanged a ae] at little
  have := Nat.le_trans cy.low (Nat.le_trans (Nat.sub_le ..) (st.frame.dom a ae).2)
  exact ⟨a,by simp [aj,ah],aq,by omega,by omega⟩

/-- Keep the companion list and its values, with the original central
value at a new index. Checking the new outside bound completes the move. -/
private theorem recenter {a b : Fin m} (old : Cross c z h u i j A s)
    (ma : a ∉ A) (mb : b ∉ A) (val : x a = z i) (kept : ∀ p ∈ A, x p = z p)
    (pos : 0 < x b) (room : x a + 1 ≤ c a)
    (small : ∀ p, p ≠ a → p ∉ A → x p ≤ s) : Cross c x h u a b A s := by
  have mapEq := List.map_congr_left kept
  refine ⟨old.nd, old.len, ma, mb, pos, room, ?_, ?_, ?_, ?_, small⟩
  · rw [val, mapEq]
    exact old.cap
  · rw [List.map_cons, val, mapEq]
    exact old.att
  · rw [val]
    exact old.low
  · intro p hp
    rw [kept p hp]
    exact old.high p hp

/-- Put the old first-row recipient value at j and the old second-row
recipient value at g. The difference in capacity between g and j is
removed from the first-row value that moves from g to i. -/
theorem move_three (st : Arena c z R h k d u v E i j A s)
    (cy : Cross c (other c z) k v j i H t) (tiny : c i < t)
    (ge : g ∈ E) (ga : g ∉ A) (gh : g ∉ H) :
    ∃ x, Feasible c R x ∧ Cross c x h u j g A s ∧
      Cross c (other c x) k v g j H t ∧ other c x g = other c z j ∧ 0 < x i ∧
      ∀ a ∈ A, x a = z a := by
  have gi : g ≠ i := fun e => st.frame.mi (e ▸ ge)
  have gj : g ≠ j := fun e => st.frame.mj (e ▸ ge)
  have cij := st.frame.ij
  have cg := (st.frame.dom g ge).2
  have gx := st.jump.small g gi ga
  have gy := cy.small g gj gh
  have tx := st.jump.low
  have ty := cy.low
  have room := st.jump.room
  have pos := st.jump.pos
  have cap := st.hz.1 j
  have capG := st.hz.1 g
  unfold other at gy ty
  have bound : z j + (c g - c j) ≤ z g := by omega
  let r : Row m := fun a => if a = g then z j + (c g - c j) else z a
  have nd : [i, j, g].Nodup := by simp [cij, gi.symm, gj.symm]
  have off : ∀ a, a ∉ [i, j, g] → r a = z a := by
    intro a ha
    have ag : a ≠ g := fun e => ha (by simp [e])
    simp [r, ag]
  have fit : ∀ a ∈ [g], r a ≤ c a := by
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    simp [r]
    omega
  obtain ⟨x, hx, xi, xj, away⟩ := fill_pair (r := r)
    (s := z g - (c g - c j)) (t := z i) st.hz nd (List.Perm.refl _)
    off fit (by omega) (by omega) (by simp [r]; omega)
  have xg : x g = z j + (c g - c j) := by
    rw [away g gi gj]
    simp [r]
  have same (a) (ai : a ≠ i) (aj : a ≠ j) (ag : a ≠ g) : x a = z a := by
    rw [away a ai aj]
    simp [r, ag]
  have fixedA (a) (ha : a ∈ A) : x a = z a :=
    same a (fun e => st.jump.mi (e ▸ ha)) (fun e => st.jump.mj (e ▸ ha))
      (fun e => ga (e ▸ ha))
  have fixedH (a) (ha : a ∈ H) : other c x a = other c z a :=
    congrArg (c a - ·) (same a (fun e => cy.mj (e ▸ ha)) (fun e => cy.mi (e ▸ ha))
      (fun e => gh (e ▸ ha)))
  have yg : other c x g = other c z j := by
    unfold other
    omega
  refine ⟨x, hx, ?_, ?_, yg, by omega, fixedA⟩
  · refine recenter st.jump st.jump.mj ga xj fixedA (by omega) (by omega) ?_
    intro a aj aa
    by_cases ai : a = i
    · subst a
      omega
    by_cases ag : a = g
    · subst a
      omega
    rw [same a ai aj ag]
    exact st.jump.small a ai aa
  · have positive : 0 < other c x j := by
      unfold other
      omega
    have space : other c x g + 1 ≤ c g :=
      Nat.le_trans (by rw [yg]; exact cy.room) cg
    refine recenter cy gh cy.mi yg fixedH positive space ?_
    intro a ag ah
    by_cases ai : a = i
    · subst a
      unfold other
      omega
    by_cases aj : a = j
    · subst a
      unfold other
      omega
    have eq : other c x a = other c z a := congrArg (c a - ·) (same a ai aj ag)
    rw [eq]
    exact cy.small a aj ah

theorem no_spare (lim : Limit c R h k d u v) (st : Arena c z R h k d u v E i j A s)
    (cy : Cross c (other c z) k v j i H t) (parts : Parts E A H [] U W)
    (tiny : c i < t) (low : ∀ a ∈ U, other c z a ≤ 1) : False :=
  no_spare_budget lim.budget st cy parts tiny low

end Transfers.Dimension
