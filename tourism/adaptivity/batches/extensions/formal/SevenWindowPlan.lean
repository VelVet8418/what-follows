import SevenStarLong
namespace Transfers.SevenTight
open SevenSmall
variable {R δ D B : Nat} {c x y z : Row 7} {V : Int} {t : Col}

theorem Star.zero_tail (g : Star c R V δ) (hx : Feasible c R x)
    (yes : label c R V x = true) (ht : t ∉ core) (live : 0 < x t) :
    0 < x 0 := by
  apply Nat.lt_of_not_ge
  intro small
  obtain ⟨⟨W,nd,len,full⟩,_⟩ := voteN_true.mp yes
  have mem := present hx nd full live
  let u : Row 7 := fun i => if i=0 then 0 else c i
  have ub := Six.sum_mono x u W (by
    intro i _
    unfold u
    split
    next e => subst i; exact small
    exact hx.1 i)
  have lead : Capacity.Leading u 2 (c 2) [1,2] := by
    refine ⟨by decide,rfl,?_,?_⟩
    · intro i hi
      have := g.desc 1 2 (by decide)
      simp at hi
      rcases hi with rfl|rfl <;> simp [u,this]
    intro i hi
    by_cases e : i = 0
    · simp [u,e]
    simp only [u,ite_eq_right e]
    exact g.desc 2 i ((by decide : ∀ i : Col, i ∉ [1,2] → i ≠ 0 → 2 ≤ i) i hi e)
  have cap := OrderedGap.top_bound lead.nd lead.hi lead.lo (nd.erase t)
    (by rw [List.length_erase_of_mem mem,len,lead.len]; decide)
  rw [Batch.list_mass u mem] at ub
  have tail : u t ≤ c 5 := by unfold u; split; exact Nat.zero_le _; exact g.toOrdered.tail_le ht
  change (List.map u (W.erase t)).sum ≤ c 1 + (c 2 + 0) at cap
  have := g.far
  omega

def focus (c : Row 7) (R δ : Nat) (x : Row 7) :=
  0 < x 0 ∧ x 4 = 0 ∧ ∃ i ∈ mid, Interval c δ (R-x 0) i

theorem Star.tail_focus (g : Star c R V δ) (hx : Feasible c R x)
    (yes : label c R V x = true) (ht : t ∉ core) (live : 0 < x t)
    (long : x 0+c 4+c 5 < R) : focus c R δ x := by
  have active := g.zero_tail hx yes ht live
  have tail := (by decide : ∀ t : Col, t ∉ core → t = 5 ∨ t = 6) t ht
  have empty : x 4 = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro h4
    have nd := (by decide : ∀ t : Col, t ∉ core → [0,4,t].Nodup) t ht
    have off (i) (hi : i ∉ [(0 : Col),4,t]) : x i = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro h
      apply no_four hx yes (List.nodup_cons.mpr ⟨hi,nd⟩) rfl
      intro l hl
      simp at hl
      rcases hl with rfl|rfl|rfl|rfl <;> assumption
    have sum := Batch.total_supported nd off
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at sum
    have := hx.2
    have := hx.1 4
    have := Nat.le_trans (hx.1 t) (g.toOrdered.tail_le ht)
    omega
  refine ⟨active,empty,?_⟩
  rcases g.cases_long hx yes active empty long with ⟨i,hi,pass⟩|⟨i,hi,j,hj,ij,pair⟩
  · exact ⟨i,hi,pass.1⟩
  have nd := (by decide : ∀ i j : Col, i ∈ mid → j ∈ mid → i ≠ j → [0,i,j].Nodup)
    i j hi hj ij
  have miss : t ∉ [(0 : Col),i,j] := by
    intro h
    exact ht ((by decide : ∀ i j : Col, i ∈ mid → j ∈ mid → [0,i,j] ⊆ core) i j hi hj h)
  have h := pair.2.2.2
  have mass : total x ≤ ([(0 : Col),i,j].map x).sum := by
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    have := hx.2
    omega
  exact False.elim ((Nat.ne_of_gt live) (Gap.outside_zero nd mass miss))

theorem Star.plan (g : Star c R V δ) : TwoBatchAtMost c R (label c R V) 5 := by
  apply two_batch_iff.mpr
  refine ⟨[0,4],?_⟩
  intro z _
  by_cases short : R ≤ z 0+c 4+c 5
  · refine ⟨[3,5,6],by decide,?_⟩
    intro x y hx hy ax ay read
    apply g.short_fixed hx hy (by rw [ax 0 (by decide)]; exact short)
    intro i hi
    rcases (by decide : ∀ i : Col, i ∈ [0,3,4,5,6] → i ∈ [0,4] ∨ i ∈ [3,5,6]) i hi with h|h
    · exact (ax _ h).trans (ay _ h).symm
    exact read i h
  by_cases branch : focus c R δ z
  · obtain ⟨active,empty,i,hi,test⟩ := branch
    refine ⟨[i,5,6],by simp,?_⟩
    intro x y hx hy ax ay read
    have ax0 := ax 0 (by decide)
    have ay0 := ay 0 (by decide)
    have ax4 := ax 4 (by decide)
    have ay4 := ay 4 (by decide)
    exact Bool.eq_iff_iff.mpr
      ⟨fun yes => g.match_long hx hy yes (by omega) (by omega) (by omega) hi
        (by rw [ax0]; exact test) (by omega) (by omega) read,
       fun yes => g.match_long hy hx yes (by omega) (by omega) (by omega) hi
        (by rw [ay0]; exact test) (by omega) (by omega) (fun i h => (read i h).symm)⟩
  refine ⟨mid,by decide,?_⟩
  intro x y hx hy ax ay read
  have same : Agree core x y := by
    intro i hi
    rcases (by decide : ∀ i : Col, i ∈ core → i ∈ [0,4] ∨ i ∈ mid) i hi with h|h
    · exact (ax _ h).trans (ay _ h).symm
    exact read i h
  have full (u) (hu : Feasible c R u) (au : Agree [0,4] u z)
      (yes : label c R V u = true) : R ≤ mass u core := by
    have off (t) (ht : t ∉ core) : u t = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro h
      apply branch
      have hit := g.tail_focus hu yes ht h (by rw [au 0 (by decide)]; omega)
      unfold focus at hit
      rw [au 0 (by decide),au 4 (by decide)] at hit
      exact hit
    unfold mass
    rw [← Batch.total_supported (by decide : core.Nodup) off,hu.2]
    exact Nat.le_refl _
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro yes
    rw [← same_full (by decide : core.Nodup) hx hy same (full x hx ax yes)]
    exact yes
  intro yes
  rw [← same_full (by decide : core.Nodup) hy hx (fun i h => (same i h).symm) (full y hy ay yes)]
  exact yes

theorem window_bound (o : Ordered c) (wide : (R : Int)+V ≤ (mass c four : Int)+c 5)
    (tree : AdaptiveAtMost c R (label c R V) D) :
    TwoBatchAtMost c R (label c R V) (D+1) := by
  apply Classical.byContradiction
  intro loss
  obtain ⟨rfl,_,_,_,h⟩ := reduction o tree loss
  have cap : (R : Int)+V ≤ mass c core := by
    have := o.desc 4 5 (by decide)
    simp only [mass,four,core,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at wide ⊢
    omega
  obtain ⟨hard,low⟩ := h.resolve_left (by omega)
  obtain ⟨_,g⟩ := Window.star (show Window c R V from ⟨hard,low,wide⟩)
  exact loss g.plan

theorem window_gap (o : Ordered c) (wide : (R : Int)+V ≤ (mass c four : Int)+c 5)
    (tree : AdaptiveMinimum c R (label c R V) D)
    (batch : TwoBatchMinimum c R (label c R V) B) : B ≤ D+1 :=
  batch.2 _ (window_bound o wide tree.1)

#print axioms Star.plan
#print axioms window_gap
end Transfers.SevenTight
