import SevenPeakUnit

/-!
# Surviving near-maximum instances have a long first row
-/
namespace Transfers.SevenTight
open ThirdPosition

variable {R d : Nat} {c : Row 7} {V : Int}

structure Exceptional (c : Row 7) (R : Nat) (V : Int) : Prop extends Ordered c where
  near : (mass c top : Int) = V+1
  need : (mass c four : Int) - c 1 < V
  tie : c 2 = c 3
  split : c 4 = c 2 ∨ c 4 + 2 ≤ c 2
  unit : c 5 = 1
  last : c 6 = 1
  long : c 2 + 2 < R

theorem Hard.short_excluded (g : Hard c R V d)
    (near : (mass c top : Int) = V+1) (tie : c 2 = c 3) : c 2 + 2 < R := by
  apply Nat.lt_of_not_ge
  intro short
  have depth := g.peak_three (Int.le_of_eq near)
  subst d
  obtain ⟨t,sol,dep⟩ := g.tree
  have sh : Shallow c R V t := ⟨g.pos,sol,dep⟩
  let X (i j : Fin 7) := triple i 0 (R-2) 1 1 j
  apply sh.unit_fork X
  · intro k i j a b h l
    simp only [X,triple,h,l]
  intro i hi j hj
  have nd : [i,(0 : Fin 7),j].Nodup :=
    (by decide : ∀ i j : Fin 7, i ∈ [2,3] → j ∈ [5,6] → [i,0,j].Nodup) i j hi hj
  have i0 : i ≠ 0 := by simp at hi; omega
  have ji : j ≠ i := by simp at hi hj; omega
  have j0 : j ≠ 0 := by simp at hj; omega
  have ci : c i = c 2 := by
    simp at hi
    rcases hi with rfl|rfl <;> omega
  have high := g.high
  have big : 2 ≤ X i j i := by simp [X,triple]; omega
  have one : X i j 0 = 1 := by simp [X,triple,Ne.symm i0]
  have unit : X i j j = 1 := by simp [X,triple,ji,j0]
  obtain ⟨hx,yes⟩ := viable nd (by simp : j ∈ [j]) (by omega : R-2 ≤ c i)
    (g.pos 0) (g.pos j) (by omega : R-2+1+1=R)
    (W := []) (v := -2) (by decide) rfl (by simp) (by simp) (by simp)
  change Feasible c R (X i j) at hx
  have off (l) (hl : l ∉ [i,(0 : Fin 7),j]) : X i j l = 0 := by
    simp at hl
    simp [X,triple,hl]
  have p : Pass c R V (X i j) [i,0,j] := by
    refine ⟨hx,voteN_true.mpr ⟨(voteN_true.mp yes).1,?_⟩,nd,rfl,?_,off⟩
    · have h1 := off 1 (by simp at hi hj ⊢; omega)
      have m := g.pos 0
      simp only [mass,top,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at near
      simp at hi
      rcases hi with rfl|rfl
      · have h3 := off 3 (by simp at hj ⊢; omega)
        refine ⟨[0,1,3],by decide,rfl,?_⟩
        change V-1 < (↑([(0 : Fin 7),1,3].map (other c (X 2 j))).sum : Int)
        simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,other,h1,h3,one]
        omega
      have h2 := off 2 (by simp at hj ⊢; omega)
      refine ⟨[0,1,2],by decide,rfl,?_⟩
      change V-1 < (↑([(0 : Fin 7),1,2].map (other c (X 3 j))).sum : Int)
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,other,h1,h2,one]
      omega
    intro k hk
    simp at hk
    rcases hk with rfl|rfl|rfl <;> omega
  refine ⟨hx,sh.forced p (by simp) big,sh.alternative hx p.yes unit ?_⟩
  intro u hu
  have ju : j ≠ u := by simp at hu hj; omega
  have room := g.room.1
  have large := g.desc u 4 ((by decide : ∀ u : Fin 7, u ∈ [0,1] → u ≤ 4) u hu)
  have small : X i j u ≤ 1 := by
    simp at hu
    rcases hu with rfl|rfl
    · omega
    rw [off 1 (by simp at hi hj ⊢; omega)]
    decide
  refine ⟨ju,by omega,?_⟩
  intro y hy tr yy
  obtain ⟨_,W,nw,len,cap⟩ := voteN_true.mp yy
  obtain ⟨ok,allow⟩ := g.toOrdered.allowance (Int.le_of_eq near) hy nw len cap
  have zero := g.need (Int.le_of_eq near) nw len ok (i := 0) (by decide)
  have req := g.need (Int.le_of_eq near) nw len ok hu
  have gain := tr.gain
  by_cases eq : u = 0
  · subst u
    have := at_most_mass y zero
    omega
  have := tr.off 0 j0.symm (Ne.symm eq)
  have other' := nw.mem_erase_iff.mpr (And.intro eq req)
  have lower := at_most_mass y other'
  unfold mass at allow lower
  rw [Batch.list_mass y zero] at allow
  omega

theorem Hard.exceptional (g : Hard c R V d) (near : (mass c top : Int) ≤ V+1) :
    Exceptional c R V := by
  obtain ⟨peak,unit⟩ := g.peak_five near
  have left : (mass c core : Int) ≠ V + c 2 + c 4 := g.no_tight_pair near (k := 4) (by decide)
  have right : (mass c core : Int) ≠ V + c 2 + c 3 := g.no_tight_pair near (k := 3) (by decide)
  have ord := g.desc 2 3 (by decide)
  have ord' := g.desc 3 4 (by decide)
  have mid : (mass c top : Int) = V+1 ∧ c 2 = c 3 ∧ (c 4 = c 2 ∨ c 4 + 2 ≤ c 2) := by
    simp only [mass,top,four,core,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      at peak near left right ⊢

    omega
  have := g.desc 5 6 (by decide)
  have := g.pos 6
  exact ⟨g.toOrdered,mid.1,g.mandatory_two near,mid.2.1,mid.2.2,unit,by omega,
    g.short_excluded mid.1 mid.2.1⟩

#print axioms Hard.exceptional

end Transfers.SevenTight
