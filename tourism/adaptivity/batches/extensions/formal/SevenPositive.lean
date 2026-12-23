import SixTight
namespace Transfers.Six
open Batch

variable {m R v q h u : Nat} {c x y : Row m} {r j k l i a b t : Fin m} {V : Int}
variable {p : Nat → Fin m}

/-- Choosing the alternative maximizer rules out ties with p 0. -/
theorem Zero.impossible_many (z : Zero c R V r v j p a u)
    (bad : ¬GoodBranch c R (test c R V) r v) : False := by
  obtain ⟨ka,nq,s,act,sa,sp⟩ := z.facts bad
  have room := Active.room z.d.run act
  have hi := z.top.ge _ (z.d.run.pr 0) (z.d.run.pk 0)
  have strict : c (p 0) ≠ c a := by
    intro tie
    have alt : Top c r j (p 0) :=
      ⟨z.d.run.pr 0,z.d.run.pk 0,fun i ir ij => by rw [tie]; exact z.top.ge i ir ij⟩
    have other : Zero c R V r v j p (p 0) u := ⟨z.d,alt,z.u2,z.sum,z.fit,z.vr⟩
    exact (other.facts bad).1 rfl
  have := z.sum
  have := z.fit
  obtain ⟨x,y,hx,hy,xr,yr,xj,yj,yes,no⟩ := act
  have sj : s ≤ c j := by rw [← xj]; exact hx.1 _
  have ne : x a ≠ y a := by
    intro eq
    exact no ((z.d.run.tree x y hx hy xr yr (xj.trans yj.symm) (by rw [xj,sa,eq])).symm.trans yes)
  have ss := sub3 hy z.d.run.kr z.top.ar z.top.aj
  have amt := z.d.amount hx xr xj yes
  rw [sa] at amt
  by_cases zero : x a = 0
  · have unit : y a = 1 := by omega
    have dy : Pack c R r v j s a 1 y := ⟨hy,z.d.run.kr,z.top.ar,z.top.aj.symm,yr,yj,unit,by omega⟩
    obtain ⟨l,dl⟩ := pack z.d.run.kr (z.d.run.pr 0) (z.d.run.pk 0).symm z.vr sj (z.d.pos _) dy.sum
    apply z.unit ka nq dl dy _ no
    rw [← z.d.run.tree x l hx dl.ok xr dl.xr (xj.trans dl.xj.symm) (by
      rw [xj,sa,zero,dl.off z.top.aj ka.symm z.top.ar])]
    exact yes
  have dx : Pack c R r v j s a (x a) x :=
    ⟨hx,z.d.run.kr,z.top.ar,z.top.aj.symm,xr,xj,rfl,by omega⟩
  obtain ⟨l,dl⟩ := pack z.d.run.kr (z.d.run.pr 0) (z.d.run.pk 0).symm z.vr sj
    (show x a ≤ c (p 0) by omega) dx.sum
  apply z.large ka nq (by omega) dx dl sp yes
  intro pass
  by_cases big : x a ≥ 2
  · have budget := z.d.amount dl.ok dl.xr dl.xj pass
    rw [sa,dl.off z.top.aj ka.symm z.top.ar] at budget
    omega
  have ya : y a = 0 := by omega
  apply no
  rw [← z.d.run.tree l y dl.ok hy dl.xr yr (dl.xj.trans yj.symm) (by
    rw [dl.xj,sa,dl.off z.top.aj ka.symm z.top.ar,ya])]
  exact pass

#print axioms Zero.impossible_many

theorem Lift.zero_fails_many (d : Lift c R V r v j p)
    (bad : ¬GoodBranch c R (test c R V) r v) :
    NoZero c R V r v j := by
  intro x hx xr xj yes
  have n := room_three d.run bad
  have amt := d.amount hx xr xj yes
  have := hx.1 (p 0)
  obtain ⟨a,top⟩ := get_top c d.size r j
  have z : Zero c R V r v j p a (R-v-1) :=
    ⟨d,top,by omega,by omega,by omega,by rw [← xr]; exact hx.1 _⟩
  exact z.impossible_many bad

/-- Exact positive-root dichotomy, using the project's decision-tree and peak semantics.
    A branch requiring more than three simultaneous follow-up queries yields a
    two-batch strategy of total cost at most four on the whole slice. -/
theorem positive_root_many (size : 6 ≤ m) (pos : ∀ i, 0 < c i)
    (sol : (Tree.ask r next).Solves c R (voteN c 3 3 (↑R-1) V))
    (depth : (Tree.ask r next).Within c R 3)
    (pv : 0 < v) (bad : ¬GoodBranch c R (voteN c 3 3 (↑R-1) V) r v) :
    TwoBatchAtMost c R (voteN c 3 3 (↑R-1) V) 4 := by
  obtain ⟨j,p,run⟩ := get_run (by omega) sol depth v
  have d : Lift c R V r v j p := ⟨run,by omega,pos,pv⟩
  exact d.no_zero_batch bad (d.zero_fails_many bad) sol depth

theorem positive_or_zero_many (size : 6 ≤ m) (pos : ∀ i, 0 < c i)
    (sol : (Tree.ask r next).Solves c R (voteN c 3 3 (↑R-1) V))
    (depth : (Tree.ask r next).Within c R 3)
    (zero : GoodBranch c R (voteN c 3 3 (↑R-1) V) r 0) :
    TwoBatchAtMost c R (voteN c 3 3 (↑R-1) V) 4 := by
  apply Classical.byContradiction
  intro no
  apply no
  apply branches_batch (r := r)
  intro x _
  by_cases z : x r = 0
  · rw [z]; exact zero
  exact Classical.byContradiction
    (fun bad => no (positive_root_many size pos sol depth (Nat.pos_of_ne_zero z) bad))

#print axioms positive_root_many
#print axioms positive_or_zero_many
