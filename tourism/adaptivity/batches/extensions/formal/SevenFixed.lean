import SevenGame
namespace Transfers.Seven.Strict
open Transfers.Six
open Batch
set_option maxHeartbeats 12000000
variable {m R v q L K T H X i k l N : Nat} {c x y : Row m} {r j A a b d E : Fin m}
variable {p : Nat → Fin m} {U V : Int} {f : Row m → Bool} {next : Nat → Tree m}

theorem Link.opposite (g : Link c R U V r v j A p L K T H) (h : Frame r j A a b d E)
    (rise : Rise v (c r-v) (c j) (c A) (c a) (c b) (c d) (c E) L K T (slot A a b d p))
    (fall : Rise (c r-v) v (c j) (c A) (c b) (c a) (c d) (c E) K L H (rev (c j) (slot A b a d p))) :
    p (c j)=a ∧ p 0=b ∧ ¬Varies c R (voteN c 3 3 U V) r v j p A := by
  obtain ⟨q,u,G,pick,first⟩ := rise
  obtain ⟨t,w,M,pick',second⟩ := fall
  have g₁ := g.game h
  have g₂ := (g.game h.abSwap).flip g.kp (g.totalEq h.abSwap)
  have := first.classify g₁.ha g₁.pb g₁.pc g₁.pd g₁.lp
  have := second.classify g₂.ha g₂.pb g₂.pc g₂.pd g₂.lp
  have := first.ua; have := second.ua
  unfold Strong at *
  have pa := (first.extreme g₁ pick (by omega) (by omega)).1
  have pb := (second.extreme g₂ pick' (by omega) (by omega)).1
  unfold rev at pb
  rw [Nat.sub_self] at pb
  refine ⟨slot_one.mp pa,slot_one.mp pb,?_⟩
  intro act
  obtain ⟨_,_,_,uni⟩ := g.uni h act
  exact g₁.noUni g₂ (g.totalEq h) first pick second pick' uni

theorem Link.paired (g : Link c R U V r v j A p L K T H) (h : Frame r j A a b d E)
    (va : Varies c R (voteN c 3 3 U V) r v j p a)
    (vb : Varies c R (voteN c 3 3 U V) r v j p b) :
    ((p (c j)=a ∧ p 0=b) ∨ (p 0=a ∧ p (c j)=b)) ∧ ¬Varies c R (voteN c 3 3 U V) r v j p A := by
  have ab : a ≠ b := by have nd := h.nd; simp at nd; grind
  rcases g.either h va with rise|fall <;> rcases g.either h.abSwap vb with rise'|fall'
  · obtain ⟨_,_,_,pick,first⟩ := rise
    obtain ⟨_,_,_,pick',second⟩ := rise'
    have pa := slot_one.mp (first.endpoint (g.game h) pick).1
    have pb := slot_one.mp (second.endpoint (g.game h.abSwap) pick').1
    omega
  · obtain ⟨pa,pb,no⟩ := g.opposite h rise fall'
    exact ⟨.inl ⟨pa,pb⟩,no⟩
  · obtain ⟨pb,pa,no⟩ := g.opposite h.abSwap rise' fall
    exact ⟨.inr ⟨pa,pb⟩,no⟩
  obtain ⟨_,_,_,pick,first⟩ := fall
  obtain ⟨_,_,_,pick',second⟩ := fall'
  have pa := (first.endpoint ((g.game h).flip g.kp (g.totalEq h)) pick).1
  have pb := (second.endpoint ((g.game h.abSwap).flip g.kp (g.totalEq h.abSwap)) pick').1
  unfold rev at pa pb
  have := slot_one.mp pa
  have := slot_one.mp pb
  omega

theorem fillFrame (size : m=7) (nd : [r,j,A,a,b].Nodup) : ∃ d E, Frame r j A a b d E := by
  obtain ⟨d,_,miss⟩ := untouched (Q := [r,j,A,a,b]) (List.nodup_finRange m) (by simp; omega)
  obtain ⟨E,_,miss'⟩ := untouched (Q := [r,j,A,a,b,d]) (List.nodup_finRange m) (by simp; omega)
  simp at nd miss miss'
  exact ⟨d,E,size,by simp; grind⟩

theorem Link.fixed (g : Link c R U V r v j A p L K T H) (size : m=7) :
    GoodBranch c R (voteN c 3 3 U V) r v := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨a,ar,aj,aA,_,va⟩ := outside g.run bad A A
  obtain ⟨b,br,bj,bA,ba,vb⟩ := outside g.run bad A a
  have jr := g.run.kr; have Ar := g.top.ar; have Aj := g.top.aj
  obtain ⟨d,E,h⟩ := fillFrame (r := r) (j := j) (A := A) (a := a) (b := b) size (by simp; grind)
  obtain ⟨pair,no⟩ := g.paired h va vb
  obtain ⟨i,ir,ij,ia,ib,vi⟩ := outside g.run bad a b
  by_cases eq : i=A
  · subst i; exact no vi
  obtain ⟨d',E',h'⟩ := fillFrame (r := r) (j := j) (A := A) (a := a) (b := i) size (by simp; grind)
  have := (g.paired h' va vi).1
  omega
#print axioms Link.fixed
