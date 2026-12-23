import SevenPeakGuard
import SevenOverlap

/-!
# The exceptional two-list plan and the unrestricted near-maximum theorem
-/
namespace Transfers.SevenTight

variable {R D B : Nat} {c x y : Row 7} {V : Int}

theorem Exceptional.closed (g : Exceptional c R V) (hx : Feasible c R x)
    (yes : label c R V x = true) (shut : ¬ OpenReply c x) :
    x 0 = 0 ∧ x 1 = 0 ∧ (x 2 = 1 ∨ x 3 = 1) := by
  unfold OpenReply at shut
  simp only [not_or] at shut
  have small := g.split.resolve_left shut.1
  obtain ⟨_,W,nd,len,cap⟩ := voteN_true.mp yes
  obtain ⟨ok,allow⟩ := g.toOrdered.allowance (Int.le_of_eq g.near) hx nd len cap
  have h0 := g.toOrdered.required nd len ok (i := 0) (by
    have := g.desc 0 1 (by decide)
    have := g.need
    omega)
  have h1 := g.toOrdered.required nd len ok g.need
  have second := nd.mem_erase_iff.mpr (And.intro (by decide : (1 : Fin 7) ≠ 0) h1)
  have size : ((W.erase 0).erase 1).length = 1 := by
    rw [List.length_erase_of_mem second,List.length_erase_of_mem h0,len]
  obtain ⟨k,hk⟩ := List.length_eq_one_iff.mp size
  have mem : k ∈ (W.erase 0).erase 1 := by simp [hk]
  obtain ⟨n1,hw⟩ := (nd.erase 0).mem_erase_iff.mp mem
  have n0 := (nd.mem_erase_iff.mp hw).1
  unfold mass at ok allow
  rw [Batch.list_mass c h0,Batch.list_mass c second,hk] at ok
  rw [Batch.list_mass x h0,Batch.list_mass x second,hk] at allow
  have near := g.near
  simp only [mass,top,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at ok allow near
  by_cases low : 4 ≤ k
  · have := g.desc 4 k low
    omega
  have cases' : k = 2 ∨ k = 3 := by omega
  rcases cases' with rfl|rfl <;> omega

theorem Exceptional.short_retain (g : Exceptional c R V)
    (hx : Feasible c R x) (hy : Feasible c R y)
    (same : x 2 = y 2 ∧ x 3 = y 3)
    (read : Agree [0,1] x y)
    (short : R ≤ x 2+x 3+1) (shut : ¬ OpenReply c x)
    (yes : label c R V x = true) : label c R V y = true := by
  obtain ⟨a,b,alt⟩ := g.closed hx yes shut
  have := read 0 (by decide)
  have := read 1 (by decide)
  have := hy.2
  have := total7 y
  apply voteN_true.mpr
  constructor
  · by_cases y4 : 0 < y 4
    · refine ⟨[2,3,4],by decide,rfl,?_⟩
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    by_cases y5 : 0 < y 5
    · refine ⟨[2,3,5],by decide,rfl,?_⟩
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    refine ⟨[2,3,6],by decide,rfl,?_⟩
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  rcases alt with u|u
  · exact g.witness hy (k := 2) (by decide) rfl (by omega)
  exact g.witness hy (k := 3) (by decide) g.tie.symm (by omega)

theorem Exceptional.long_retain (g : Exceptional c R V)
    (hx : Feasible c R x) (hy : Feasible c R y)
    (same : x 2 = y 2 ∧ x 3 = y 3) (read : x 4 = y 4)
    (long : x 2+x 3+1 < R) (shut : ¬ OpenReply c x)
    (yes : label c R V x = true) : label c R V y = true := by
  obtain ⟨a,b,_⟩ := g.closed hx yes shut
  unfold OpenReply at shut
  simp only [not_or] at shut
  have := hx.2
  have := total7 x
  have := hx.1 5
  have := hx.1 6
  have := g.unit
  have := g.last
  have pos4 : 0 < x 4 := by
    apply Nat.lt_of_not_ge
    intro neg
    apply no_four hx yes (W := [2,3,5,6]) (by decide) rfl
    intro i hi
    simp at hi
    rcases hi with rfl|rfl|rfl|rfl <;> omega
  have tail (i) (hi : i ∈ [(5 : Fin 7),6]) : x i = 0 := by
    apply Decidable.byContradiction
    intro ne
    have nd := (by decide : ∀ i : Fin 7, i ∈ [5,6] → [2,3,4,i].Nodup) i hi
    apply no_four hx yes nd rfl
    intro l hl
    simp at hl
    rcases hl with rfl|rfl|rfl|rfl <;> omega
  have := tail 5 (by decide)
  have := tail 6 (by decide)
  have := hy.2
  have := total7 y
  have eq : x = y := by
    funext i
    have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  rw [← eq]
  exact yes

theorem Exceptional.plan (g : Exceptional c R V) :
    TwoBatchAtMost c R (label c R V) 4 := by
  apply two_batch_iff.mpr
  refine ⟨[2,3],?_⟩
  intro z _
  by_cases open' : OpenReply c z
  · refine ⟨[4,5],by decide,?_⟩
    intro x y hx hy ax ay other
    have work := g.guard x y hx hy (by
      intro k hk
      simp at hk
      rcases hk with rfl|rfl|rfl|rfl
      · exact (ax _ (by decide)).trans (ay _ (by decide)).symm
      · exact (ax _ (by decide)).trans (ay _ (by decide)).symm
      · exact other _ (by decide)
      exact other _ (by decide))
    unfold guarded at work
    unfold OpenReply at open'
    rw [ax 2 (by decide),ax 3 (by decide),ay 2 (by decide),ay 3 (by decide),
      ite_eq_left open',ite_eq_left open'] at work
    exact work
  have shut (x) (h : Agree [2,3] x z) : ¬ OpenReply c x := by
    unfold OpenReply
    rw [h 2 (by decide),h 3 (by decide)]
    exact open'
  by_cases short : R ≤ z 2+z 3+1
  · refine ⟨[0,1],by decide,?_⟩
    intro x y hx hy ax ay test
    have x2 := ax 2 (by decide)
    have x3 := ax 3 (by decide)
    have y2 := ay 2 (by decide)
    have y3 := ay 3 (by decide)
    exact Bool.eq_iff_iff.mpr
      ⟨g.short_retain hx hy (by omega) test (by omega) (shut x ax),
       g.short_retain hy hx (by omega) (fun i hi => (test i hi).symm) (by omega) (shut y ay)⟩
  refine ⟨[4],by decide,?_⟩
  intro x y hx hy ax ay test
  have x2 := ax 2 (by decide)
  have x3 := ax 3 (by decide)
  have y2 := ay 2 (by decide)
  have y3 := ay 3 (by decide)
  have eq := test 4 (by decide)
  exact Bool.eq_iff_iff.mpr
    ⟨g.long_retain hx hy (by omega) eq (by omega) (shut x ax),
     g.long_retain hy hx (by omega) eq.symm (by omega) (shut y ay)⟩

theorem peak_bound (o : Ordered c) (high : 6 ≤ R)
    (cap : (R : Int) + V ≤ mass c core) (near : (mass c top : Int) ≤ V+1)
    (tree : AdaptiveAtMost c R (label c R V) D) :
    TwoBatchAtMost c R (label c R V) (D+1) := by
  apply Classical.byContradiction
  intro bad
  have g : Hard c R V D := ⟨o,high,cap,tree,bad⟩
  exact bad ((g.exceptional near).plan.mono (by rw [g.peak_three near]; decide))

theorem peak_gap (o : Ordered c) (high : 6 ≤ R)
    (cap : (R : Int) + V ≤ mass c core) (near : (mass c top : Int) ≤ V+1)
    (tree : AdaptiveMinimum c R (label c R V) D)
    (batch : TwoBatchMinimum c R (label c R V) B) : B ≤ D+1 :=
  batch.2 _ (peak_bound o high cap near tree.1)

theorem four_bound (o : Ordered c) (high : 6 ≤ R)
    (wide : (R : Int) + V ≤ mass c four)
    (tree : AdaptiveAtMost c R (label c R V) D) :
    TwoBatchAtMost c R (label c R V) (D+1) := by
  by_cases near : (mass c top : Int) ≤ V+1
  · have cap : (R : Int) + V ≤ mass c core := by
      simp only [mass,core,four,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at wide ⊢
      omega
    exact peak_bound o high cap near tree
  exact overlap_bound o high wide (by omega) tree

theorem four_gap (o : Ordered c) (high : 6 ≤ R)
    (wide : (R : Int) + V ≤ mass c four)
    (tree : AdaptiveMinimum c R (label c R V) D)
    (batch : TwoBatchMinimum c R (label c R V) B) : B ≤ D+1 :=
  batch.2 _ (four_bound o high wide tree.1)

#print axioms Exceptional.plan
#print axioms peak_gap
#print axioms four_gap

end Transfers.SevenTight
