import SixSeed
namespace Transfers.Six
open Batch
variable {m R v q s h u : Nat} {c x y : Row m} {r j k l i a b t : Fin m} {V : Int}
variable {p : Nat → Fin m}

theorem Active.room (run : Run c R (test c R V) r v j p) (act : Active c R V r v j q) :
    v+q < R := by
  obtain ⟨x,y,hx,hy,xr,yr,xj,yj,yes,no⟩ := act
  have sx := sub3 hx run.kr (run.pr q) (run.pk q)
  have sy := sub3 hy run.kr (run.pr q) (run.pk q)
  by_cases good : v+q < R
  · exact good
  have eq := run.tree x y hx hy xr yr (xj.trans yj.symm) (by rw [xj]; omega)
  exact False.elim (no (eq.symm.trans yes))

theorem room_three (run : Run c R (test c R V) r v j p)
    (bad : ¬GoodBranch c R (test c R V) r v) : v+3 ≤ R := by
  obtain ⟨q,act,e,f⟩ := outside_pair run bad (p 0) (p 1)
  have e0 : q ≠ 0 := fun t => e (congrArg p t)
  have e1 : q ≠ 1 := fun t => f (congrArg p t)
  have := Active.room run act
  omega

structure Zero (c : Row m) (R : Nat) (V : Int) (r : Fin m) (v : Nat)
    (j : Fin m) (p : Nat → Fin m) (a : Fin m) (u : Nat) : Prop where
  d : Lift c R V r v j p
  top : Top c r j a
  u2 : u ≥ 2
  sum : v+u+1=R
  fit : u ≤ c (p 0)
  vr : v ≤ c r

theorem Zero.forced (z : Zero c R V r v j p a u)
    (hx : Feasible c R x) (xr : x r = v) (xj : x j = 0) (yes : test c R V x = true) :
    u ≤ x (p 0) := by
  have := z.sum
  have := z.u2
  have := z.d.amount hx xr xj yes
  omega

theorem Zero.distinct (z : Zero c R V r v j p a u)
    (pq : p q ≠ a) (act : Active c R V r v j q) (q0 : p q ≠ p 0)
    (ps : p s ≠ a) (act' : Active c R V r v j s) (_s0 : p s ≠ p 0)
    (qs : q < s) (diff : p q ≠ p s) : False := by
  have qp := Nat.pos_of_ne_zero (show q ≠ 0 from fun e => q0 (congrArg p e))
  obtain ⟨h,t,d⟩ := z.d.earlier z.top pq act qp ps act' qs diff
  have := d.sum
  have := d.h2
  have := z.sum
  have := z.fit
  have := z.top.ge _ (z.d.run.pr 0) (z.d.run.pk 0)
  obtain ⟨y,b⟩ := pack d.ar d.kr d.ak d.root (show q ≤ c a by omega) d.hk d.sum
  have yj := b.off d.ja d.jk d.jr
  have yes : test c R V y = true := by
    apply b.yes d.ja d.jt d.at'
    rw [b.idle d.ja d.jk,base_off _ _ d.jr,b.yj,b.idle d.at'.symm d.kt.symm]
    have := d.high
    have := d.qj
    omega
  have ge := z.forced b.ok b.xr yj yes
  by_cases e : p 0 = a
  · rw [e,b.xj] at ge; omega
  rw [b.off e q0.symm (z.d.run.pr 0)] at ge
  omega

theorem Zero.facts (z : Zero c R V r v j p a u)
    (bad : ¬GoodBranch c R (test c R V) r v) :
    p 0 ≠ a ∧ ¬Quiet c V r v j (p 0) ∧ ∃ s, Active c R V r v j s ∧ p s = a ∧ s > 0 := by
  obtain ⟨q,act,qa,q0⟩ := outside_pair z.d.run bad a (p 0)
  obtain ⟨s,act',s0,sq⟩ := outside_pair z.d.run bad (p 0) (p q)
  have qp := Nat.pos_of_ne_zero (show q ≠ 0 from fun e => q0 (congrArg p e))
  have sp := Nat.pos_of_ne_zero (show s ≠ 0 from fun e => s0 (congrArg p e))
  have sa : p s = a := by
    apply Classical.byContradiction
    intro miss
    have ne : s ≠ q := fun e => sq (congrArg p e)
    by_cases lt : q < s
    · exact z.distinct qa act q0 miss act' s0 lt sq.symm
    exact z.distinct miss act' s0 qa act q0 (by omega) sq
  refine ⟨fun e => s0 (sa.trans e.symm),?_,s,act',sa,sp⟩
  intro quiet
  obtain ⟨y,dy⟩ := pack z.d.run.kr (z.d.run.pr 0) (z.d.run.pk 0).symm z.vr
    (z.d.pos j) z.fit (show v+1+u=R by have := z.sum; omega)
  exact q0 (z.d.quiet_equal z.top qa act qp dy quiet qp)

#print axioms Zero.facts
