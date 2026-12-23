import StrictFrame
namespace Transfers.Six.Strict
open Batch
set_option maxHeartbeats 12000000
variable {m R v q L K T H X i k l : Nat} {c x y : Row m} {r j A a b d : Fin m}
variable {p : Nat → Fin m} {U V : Int} {f : Row m → Bool} {next : Nat → Tree m}


structure Link (c : Row m) (R : Nat) (U V : Int) (r : Fin m) (v : Nat) (j A : Fin m)
    (p : Nat → Fin m) (L K T H : Nat) : Prop where
  run : Run c R (voteN c 3 3 U V) r v j p
  pos : ∀ i, 0 < c i
  unique : ∀ i k, i ≠ r → k ≠ r → i ≠ k → c i ≠ c k
  top : Top c r j A
  root : v ≤ c r
  sum : v+T=R
  balance : R+(c r-v)+H=total c
  lp : L>0
  kp : K>0
  l : (L : Int)+U+1=R
  k : (K : Int)+V+1=↑(total c-R)

theorem Link.fit (g : Link c R U V r v j A p L K T H) (h : Frame r j A a b d) (hx : Feasible c R x)
    (xr : x r=v) (xj : x j=q) : Fit (c j) (c A) (c a) (c b) (c d) T q (x A) (x a) (x b) (x d) := by
  have := g.sum; have := hx.2; have := h.sum x
  exact ⟨xj ▸ hx.1 j,hx.1 A,hx.1 a,hx.1 b,hx.1 d,by omega⟩

theorem Link.win (g : Link c R U V r v j A p L K T H) (h : Frame r j A a b d) (hx : Feasible c R x)
    (xr : x r=v) (xj : x j=q) : voteN c 3 3 U V x=true ↔ Win v (c r-v) (c j) (c A) (c a) (c b) (c d) L K q (x A) (x a) (x b) (x d) := by
  subst q v
  have sl := g.l; have sk := g.k
  rw [← hx.2] at sl
  rw [← (other_feasible hx).2] at sk
  rw [voteN_true]
  exact ⟨fun ok => ⟨h.low x sl ok.1,h.low (other c x) sk ok.2⟩,
    fun ok => ⟨h.above x sl ok.1,h.above (other c x) sk ok.2⟩⟩

theorem Link.make (g : Link c R U V r v j A p L K T H) (h : Frame r j A a b d) (fit : Fit (c j) (c A) (c a) (c b) (c d) T q X i k l) :
    ∃ x, Feasible c R x ∧ x r=v ∧ x j=q ∧ x A=X ∧ x a=i ∧ x b=k ∧ x d=l := by
  let x : Row m := fun n => if n=r then v else if n=j then q else if n=A then X else
    if n=a then i else if n=b then k else l
  have nd := h.nd; simp at nd
  have hr : x r = v := by
    unfold x; simp
  have hj : x j = q := by
    unfold x; rw [ite_eq_right (show j ≠ r by omega)]; simp
  have hA : x A = X := by
    unfold x; rw [ite_eq_right (show A ≠ r by omega)]; rw [ite_eq_right (show A ≠ j by omega)]; simp
  have ha : x a = i := by
    unfold x; rw [ite_eq_right (show a ≠ r by omega)]; rw [ite_eq_right (show a ≠ j by omega)]; rw [ite_eq_right (show a ≠ A by omega)]; simp
  have hb : x b = k := by
    unfold x; rw [ite_eq_right (show b ≠ r by omega)]; rw [ite_eq_right (show b ≠ j by omega)]; rw [ite_eq_right (show b ≠ A by omega)]; rw [ite_eq_right (show b ≠ a by omega)]; simp
  have hd : x d = l := by
    unfold x; rw [ite_eq_right (show d ≠ r by omega)]; rw [ite_eq_right (show d ≠ j by omega)]; rw [ite_eq_right (show d ≠ A by omega)]; rw [ite_eq_right (show d ≠ a by omega)]; rw [ite_eq_right (show d ≠ b by omega)]
  have := g.root; have := g.sum
  unfold Fit at fit
  refine ⟨x,⟨?_,?_⟩,hr,hj,hA,ha,hb,hd⟩
  · intro n; rcases h.cover n with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  rw [h.sum x]; omega
