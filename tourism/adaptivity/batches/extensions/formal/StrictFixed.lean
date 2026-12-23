import StrictGame
namespace Transfers.Six.Strict
open Batch
set_option maxHeartbeats 12000000
variable {m R v q L K T H X i k l : Nat} {c x y : Row m} {r j A a b d : Fin m}
variable {p : Nat → Fin m} {U V : Int} {f : Row m → Bool} {next : Nat → Tree m}


def Varies (c : Row m) (R : Nat) (f : Row m → Bool) (r : Fin m) (v : Nat)
    (j : Fin m) (p : Nat → Fin m) (a : Fin m) :=
  ∃ q x y, p q=a ∧ Feasible c R x ∧ Feasible c R y ∧ x r=v ∧ y r=v ∧
    x j=q ∧ y j=q ∧ f x=true ∧ f y≠true

theorem outside (run : Run c R f r v j p) (bad : ¬GoodBranch c R f r v) (a b : Fin m) :
    ∃ i, i ≠ r ∧ i ≠ j ∧ i ≠ a ∧ i ≠ b ∧ Varies c R f r v j p i := by
  apply Classical.byContradiction
  intro none
  apply bad
  refine ⟨[j,a,b],by simp,?_⟩
  intro x y hx hy xr yr same
  have eq := same j (by simp)
  by_cases e : p (x j) ∈ [a,b]
  · exact run.tree x y hx hy xr yr eq (same _ (List.mem_cons_of_mem _ e))
  simp at e
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro yes
    apply Classical.byContradiction
    intro no
    exact none ⟨_,run.pr (x j),run.pk _,e.1,e.2,x j,x,y,rfl,hx,hy,xr,yr,rfl,eq.symm,yes,no⟩
  intro yes
  apply Classical.byContradiction
  intro no
  exact none ⟨_,run.pr (x j),run.pk _,e.1,e.2,x j,y,x,rfl,hy,hx,yr,xr,eq.symm,rfl,yes,no⟩

theorem Link.active (g : Link c R U V r v j A p L K T H) (h : Frame r j A a b d) (act : Varies c R (voteN c 3 3 U V) r v j p a) :
    Active v (c r-v) (c j) (c A) (c a) (c b) (c d) L K T (fun n => c (p n)) := by
  obtain ⟨q,x,y,pick,hx,hy,xr,yr,xj,yj,yes,no⟩ := act
  exact ⟨q,_,_,_,_,_,_,_,_,congrArg c pick,g.fit h hx xr xj,g.fit h hy yr yj,
    (g.win h hx xr xj).mp yes,fun ok => no ((g.win h hy yr yj).mpr ok)⟩

theorem Link.uni (g : Link c R U V r v j A p L K T H) (h : Frame r j A a b d) (act : Varies c R (voteN c 3 3 U V) r v j p A) :
    ∃ q X G, Uni v (c r-v) (c j) (c A) (c a) (c b) (c d) L K T q X G := by
  obtain ⟨q,x,_,pick,hx,_,xr,_,xj,_,yes,_⟩ := act
  have fit := g.fit h hx xr xj
  unfold Fit at fit
  refine ⟨q,x A,x a+x b+x d,by omega,by omega,by omega,by omega,?_⟩
  intro i k l hi hk hl sum
  obtain ⟨y,hy,yr,yj,yA,ya,yb,yd⟩ := g.make h (q := q) (X := x A) (i := i) (k := k) (l := l)
    (by unfold Fit; omega)
  have eq := g.run.tree x y hx hy xr yr (xj.trans yj.symm) (by rw [xj,pick,yA])
  have ok := (g.win h hy yr yj).mp (eq.symm.trans yes)
  rw [yA,ya,yb,yd] at ok
  exact ok

theorem Link.fixed (g : Link c R U V r v j A p L K T H) (size : m=6) :
    GoodBranch c R (voteN c 3 3 U V) r v := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨a,ar,aj,aA,_,va⟩ := outside g.run bad A A
  obtain ⟨b,br,bj,bA,ba,vb⟩ := outside g.run bad A a
  obtain ⟨d,_,miss⟩ := untouched (Q := [r,j,A,a,b]) (List.nodup_finRange m) (by simp; omega)
  simp at miss
  have jr := g.run.kr; have Ar := g.top.ar; have Aj := g.top.aj
  have h : Frame r j A a b d := ⟨size,by simp; omega⟩
  obtain ⟨pair,no⟩ := paired (g.game h) (g.active h va) (g.active h.abSwap vb)
  obtain ⟨i,ir,ij,ia,ib,vi⟩ := outside g.run bad a b
  have := h.cover i
  by_cases e : i=A
  · subst i; obtain ⟨q,X,G,ok⟩ := g.uni h vi; exact no X q G ok
  have id : i=d := by omega
  subst i
  have h' := h.bcSwap
  have pair' := (paired (g.game h') (g.active h' va) (g.active h'.abSwap vi)).1
  have := (g.game h).ab; have := (g.game h).ac; have := (g.game h).bc
  omega
#print axioms Link.fixed
