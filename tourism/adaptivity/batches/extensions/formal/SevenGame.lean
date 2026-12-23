import SevenLink
import SevenEither
namespace Transfers.Seven.Strict
open Transfers.Six
open Batch
set_option maxHeartbeats 12000000
variable {m R v q L K T H X i k l N : Nat} {c x y : Row m} {r j A a b d E : Fin m}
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


def slot (A a b d : Fin m) (p : Nat → Fin m) (q : Nat) :=
  if p q = a then 1 else if p q = A then 0 else if p q = b then 2 else if p q = d then 3 else 4

theorem slot_one : slot A a b d p q = 1 ↔ p q = a := by
  unfold slot
  by_cases ha : p q = a
  · rw [ite_eq_left ha]; omega
  rw [ite_eq_right ha]
  by_cases hA : p q = A
  · rw [ite_eq_left hA]; omega
  rw [ite_eq_right hA]
  by_cases hb : p q = b
  · rw [ite_eq_left hb]; omega
  rw [ite_eq_right hb]
  by_cases hd : p q = d
  · rw [ite_eq_left hd]; omega
  rw [ite_eq_right hd]; omega

theorem Link.totalEq (g : Link c R U V r v j A p L K T H) (h : Frame r j A a b d E) :
    T+H=c j+c A+c a+c b+c d+c E := by
  have := g.sum; have := g.balance; have := h.sum c; have := g.root; omega

theorem Link.game (g : Link c R U V r v j A p L K T H) (h : Frame r j A a b d E) :
    Game v (c r-v) (c j) (c A) (c a) (c b) (c d) (c E) L K T (slot A a b d p) := by
  have nd := h.nd; simp at nd
  have range (n : Nat) : p n = A ∨ p n = a ∨ p n = b ∨ p n = d ∨ p n = E := by
    have := g.run.pr n; have := g.run.pk n; have := h.cover (p n)
    grind
  refine ⟨g.top.ge a (by grind) (by grind),g.pos b,g.pos d,g.pos E,g.lp,?_⟩
  intro q X i k l N Y i' k' l' N' fit fit' yes sameA samea sameb samed sameE
  obtain ⟨x,hx,xr,xj,xA,xa,xb,xd,xE⟩ := g.make h fit
  obtain ⟨y,hy,yr,yj,yA,ya,yb,yd,yE⟩ := g.make h fit'
  have xyes := (g.win h hx xr xj).mpr (by rw [xA,xa,xb,xd,xE]; exact yes)
  have eq : x (p (x j)) = y (p (x j)) := by
    rw [xj]
    rcases range q with t|t|t|t|t
    · rw [t,xA,yA]; exact sameA (by simp [slot,t,show A≠a by grind])
    · rw [t,xa,ya]; exact samea (by simp [slot,t])
    · rw [t,xb,yb]; exact sameb (by simp [slot,t,show b≠a by grind,show b≠A by grind])
    · rw [t,xd,yd]; exact samed (by simp [slot,t,show d≠a by grind,show d≠A by grind,show d≠b by grind])
    · rw [t,xE,yE]; exact sameE (by simp [slot,t,show E≠a by grind,show E≠A by grind,show E≠b by grind,show E≠d by grind])
  have yyes := (g.run.tree x y hx hy xr yr (xj.trans yj.symm) eq).symm.trans xyes
  have ok := (g.win h hy yr yj).mp yyes
  rw [yA,ya,yb,yd,yE] at ok
  exact ok

theorem Link.either (g : Link c R U V r v j A p L K T H) (h : Frame r j A a b d E)
    (act : Varies c R (voteN c 3 3 U V) r v j p a) :
    Rise v (c r-v) (c j) (c A) (c a) (c b) (c d) (c E) L K T (slot A a b d p) ∨
    Rise (c r-v) v (c j) (c A) (c a) (c b) (c d) (c E) K L H (rev (c j) (slot A a b d p)) := by
  obtain ⟨q,x,y,pick,hx,hy,xr,yr,xj,yj,yes,no⟩ := act
  exact (g.game h).either g.kp (g.totalEq h) (slot_one.mpr pick) (g.fit h hx xr xj)
    (g.fit h hy yr yj) ((g.win h hx xr xj).mp yes) (fun ok => no ((g.win h hy yr yj).mpr ok))

theorem Link.uni (g : Link c R U V r v j A p L K T H) (h : Frame r j A a b d E) (act : Varies c R (voteN c 3 3 U V) r v j p A) :
    ∃ q X G, Uni v (c r-v) (c j) (c A) (c a) (c b) (c d) (c E) L K T q X G := by
  obtain ⟨q,x,_,pick,hx,_,xr,_,xj,_,yes,_⟩ := act
  have fit := g.fit h hx xr xj
  unfold Fit at fit
  refine ⟨q,x A,x a+x b+x d+x E,by omega,by omega,by omega,by omega,?_⟩
  intro i k l N hi hk hl hN sum
  obtain ⟨y,hy,yr,yj,yA,ya,yb,yd,yE⟩ := g.make h (q := q) (X := x A) (i := i) (k := k) (l := l) (N := N)
    (by unfold Fit; omega)
  have eq := g.run.tree x y hx hy xr yr (xj.trans yj.symm) (by rw [xj,pick,yA])
  have ok := (g.win h hy yr yj).mp (eq.symm.trans yes)
  rw [yA,ya,yb,yd,yE] at ok
  exact ok

#print axioms Link.either
