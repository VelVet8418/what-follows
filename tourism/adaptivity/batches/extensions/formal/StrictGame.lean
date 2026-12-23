import StrictLink
namespace Transfers.Six.Strict
open Batch
set_option maxHeartbeats 12000000
variable {m R v q L K T H X i k l : Nat} {c x y : Row m} {r j A a b d : Fin m}
variable {p : Nat → Fin m} {U V : Int} {f : Row m → Bool} {next : Nat → Tree m}


theorem Link.game (g : Link c R U V r v j A p L K T H) (h : Frame r j A a b d) :
    Game v (c r-v) (c j) (c A) (c a) (c b) (c d) L K T H (fun n => c (p n)) := by
  have nd := h.nd; simp at nd
  have range (n : Nat) : p n = A ∨ p n = a ∨ p n = b ∨ p n = d := by
    have := g.run.pr n; have := g.run.pk n; have := h.cover (p n)
    omega
  refine ⟨g.pos j,g.pos a,g.pos b,g.pos d,?_,?_,?_,?_,?_,?_,g.lp,g.kp,?_,?_,?_⟩
  · have := g.top.ge a (by omega) (by omega)
    have := g.unique a A (by omega) (by omega) (by omega)
    omega
  · have := g.top.ge b (by omega) (by omega)
    have := g.unique b A (by omega) (by omega) (by omega)
    omega
  · have := g.top.ge d (by omega) (by omega)
    have := g.unique d A (by omega) (by omega) (by omega)
    omega
  · exact g.unique a b (by omega) (by omega) (by omega)
  · exact g.unique a d (by omega) (by omega) (by omega)
  · exact g.unique b d (by omega) (by omega) (by omega)
  · have := g.sum; have := g.balance; have := h.sum c; have := g.root; omega
  · intro n; rcases range n with t|t|t|t <;> simp [t]
  intro q X i k l Y i' k' l' fit fit' yes sameA samea sameb samed
  obtain ⟨x,hx,xr,xj,xA,xa,xb,xd⟩ := g.make h fit
  obtain ⟨y,hy,yr,yj,yA,ya,yb,yd⟩ := g.make h fit'
  have xyes := (g.win h hx xr xj).mpr (by rw [xA,xa,xb,xd]; exact yes)
  have eq : x (p (x j)) = y (p (x j)) := by
    rw [xj]
    rcases range q with t|t|t|t
    · rw [t,xA,yA]; exact sameA (congrArg c t)
    · rw [t,xa,ya]; exact samea (congrArg c t)
    · rw [t,xb,yb]; exact sameb (congrArg c t)
    · rw [t,xd,yd]; exact samed (congrArg c t)
  have yyes := (g.run.tree x y hx hy xr yr (xj.trans yj.symm) eq).symm.trans xyes
  have ok := (g.win h hy yr yj).mp yyes
  rw [yA,ya,yb,yd] at ok
  exact ok
#print axioms Link.game
