import SevenEmpty

/-!
# Seven or more columns force continuity at a residual mass of two

A witness of size three cannot contain all columns outside three given
positions. This replaces the distinct-capacity argument on six columns.
-/
namespace Transfers.Six
open Batch
variable {m R q h s u : Nat} {c x y z : Row m} {r j k l i a b t : Fin m} {V : Int}
variable {p : Nat → Fin m} {W : List (Fin m)}

theorem WideRun.cannot (d : WideRun c R V r j p) (qp : 0 < q) (sum : q+3=R)
    (dx : Pack c R r 0 j (q+1) l 2 x) (lk : l ≠ p q) (yes : test c R V x = true) : False := by
  obtain ⟨U,w⟩ := dx.witness yes
  obtain ⟨a,_,miss⟩ := untouched (Q := [r,j,l] ++ U) (List.nodup_finRange m)
    (by have := d.wide; rw [List.length_append,List.length_finRange,w.len]; simp; omega)
  simp at miss
  exact miss.2.2.2 (d.all_other qp sum dx lk w miss.1 miss.2.1 miss.2.2.1)

theorem WideRun.bridge (d : WideRun c R V r j p) (qp : 0 < q) (sum : q+3=R)
    (fit : q+1 ≤ c j) (pass : Pass c R V r j q) :
    Active c R V r 0 j (q+1) ∧ p q = p (q+1) := by
  obtain ⟨y,a,ar,dy,yes⟩ := d.step qp (show 2 ≥ 2 by omega) (by omega) fit pass
  obtain ⟨l,miss,cap⟩ := d.many [r,j,p q,p (q+1)] (by simp)
  simp at miss
  obtain ⟨lr,lj,lk,lb⟩ := miss
  obtain ⟨x,dx⟩ := pack d.run.kr lr (Ne.symm lj) (Nat.zero_le _) fit cap
    (show 0+(q+1)+2=R by omega)
  have bad := d.cannot qp sum dx lk
  have yr := dy.off (d.run.pr _).symm ar.symm d.run.kr.symm
  refine ⟨⟨y,x,dy.ok,dx.ok,yr,dx.xr,dy.xr,dx.xj,yes,bad⟩,?_⟩
  apply Classical.byContradiction
  intro ne
  have ay : y (p (q+1)) = 0 := by
    by_cases e : p (q+1) = a
    · rw [e,dy.xk]
    exact dy.off (Ne.symm ne) e (d.run.pk _)
  apply bad
  rw [← d.run.tree y x dy.ok dx.ok yr dx.xr (dy.xr.trans dx.xj.symm) (by
    rw [dy.xr,ay,dx.off (d.run.pk _) (Ne.symm lb) (d.run.pr _)])]
  exact yes

#print axioms WideRun.bridge

structure WideSingle (c : Row m) (R : Nat) (V : Int) (r j : Fin m)
    (p : Nat → Fin m) (q : Nat) : Prop where
  d : WideRun c R V r j p
  sum : q+1=R
  act : Active c R V r 0 j q

theorem WideSingle.fit (u : WideSingle c R V r j p q) : q ≤ c j := by
  obtain ⟨x,hx,_,xj,_⟩ := u.act.pass
  rw [← xj]
  exact hx.1 _

theorem WideSingle.classify (u : WideSingle c R V r j p q) :
    ∀ i, i ≠ r → i ≠ j → (AboveN (debit (base c j q) i) 3 V ↔
      (i = p q ↔ AboveN (debit (base c j q) (p q)) 3 V)) := by
  intro i ir ij
  by_cases e : i = p q
  · simp [e]
  obtain ⟨x,y,hx,hy,xr,yr,xj,yj,yes,no⟩ := u.act
  have ne : x (p q) ≠ y (p q) := by
    intro eq
    exact no ((u.d.run.tree x y hx hy xr yr (xj.trans yj.symm) (by rw [xj,eq])).symm.trans yes)
  have sum := u.sum
  have pr := u.d.run.pr q
  have pj := u.d.run.pk q
  have sx := sub3 hx u.d.run.kr pr pj
  have sy := sub3 hy u.d.run.kr pr pj
  obtain ⟨a,da⟩ := pack u.d.run.kr ir ij.symm (Nat.zero_le _) u.fit (u.d.pos i)
    (show 0+q+1=R by omega)
  obtain ⟨b,db⟩ := pack u.d.run.kr pr pj.symm (Nat.zero_le _) u.fit (u.d.pos _)
    (show 0+q+1=R by omega)
  rw [← da.debit,← db.debit,← da.yes_iff,← db.yes_iff]
  have zero := da.off pj (Ne.symm e) pr
  have one := db.xk
  by_cases xp : x (p q) = 1
  · have ay := u.d.run.tree a y da.ok hy da.xr yr (da.xj.trans yj.symm) (by rw [da.xj]; omega)
    have bx := u.d.run.tree b x db.ok hx db.xr xr (db.xj.trans xj.symm) (by rw [db.xj]; omega)
    simp [e,ay,bx,yes,no]
  have ax := u.d.run.tree a x da.ok hx da.xr xr (da.xj.trans xj.symm) (by rw [da.xj]; omega)
  have by' := u.d.run.tree b y db.ok hy db.xr yr (db.xj.trans yj.symm) (by rw [db.xj]; omega)
  simp [e,ax,by',yes,no]

theorem WideSingle.other (u : WideSingle c R V r j p q) (ir : i ≠ r) (ij : i ≠ j) (ik : i ≠ p q) :
    AboveN (debit (base c j q) i) 3 V ↔ ¬AboveN (debit (base c j q) (p q)) 3 V := by
  rw [u.classify i ir ij]
  simp [ik]

#print axioms WideSingle.other
