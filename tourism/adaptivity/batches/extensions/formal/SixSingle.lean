import SixBoundary
namespace Transfers.Six
open Batch

variable {m R q h s u : Nat} {c x y : Row m} {r j k l i a b t : Fin m} {V : Int}
variable {p : Nat → Fin m} {W : List (Fin m)}

def debit (z : Row m) (i : Fin m) : Row m := fun l => z l - (if l=i then 1 else 0)

theorem Pack.debit (dx : Pack c R r 0 j q i 1 x) :
    other c x = Six.debit (base c j q) i := by
  funext a
  by_cases aj : a = j
  · subst a; rw [dx.yj]; simp [Six.debit,base,dx.jk]
  by_cases ai : a = i
  · subst a; rw [dx.yk]; simp [Six.debit,base,dx.jk.symm]
  rw [dx.idle aj ai]
  simp [base,Six.debit,aj,ai]

theorem Wit.critical {z : Row m} (w : Wit (debit z i) V W)
    (ik : i ≠ k) (pi : z i > 0) (pk : z k > 0) (bad : ¬AboveN (debit z k) 3 V) :
    k ∈ W ∧ i ∉ W ∧ ↑(W.map z).sum = V+1 ∧ ∀ t, t ∉ W → z t < z k := by
  have loss : debit z i k = debit z k k + 1 := by simp [debit,ik.symm]; omega
  have gain : debit z k i = debit z i i + 1 := by simp [debit,ik]; omega
  obtain ⟨hk,mi,sum⟩ := w.lost ik.symm loss gain (by intro l lk li; simp [debit,lk,li]) bad
  have equal : W.map (debit z i) = W.map z := by
    apply List.map_congr_left
    intro l hl
    simp [debit,show l ≠ i from fun e => mi (e ▸ hl)]
  rw [equal] at sum
  refine ⟨hk,mi,sum,?_⟩
  intro t miss
  obtain ⟨a,b,ka,kb,ab,ha,hb,split⟩ := (show Wit z V W from
    ⟨w.nd,w.len,by omega⟩).split hk
  have ta : t ≠ a := fun e => miss (e ▸ ha)
  have tb : t ≠ b := fun e => miss (e ▸ hb)
  have tk : t ≠ k := fun e => miss (e ▸ hk)
  apply Nat.lt_of_not_ge
  intro le
  apply bad
  apply triple ta tb ab
  simp only [debit,ite_eq_right tk,ite_eq_right ka.symm,ite_eq_right kb.symm]
  omega

structure Single (c : Row m) (R : Nat) (V : Int) (r j : Fin m)
    (p : Nat → Fin m) (q : Nat) : Prop where
  d : Empty c R V r j p
  sum : q+1=R
  act : Active c R V r 0 j q

theorem Single.fit (u : Single c R V r j p q) : q ≤ c j := by
  obtain ⟨x,hx,_,xj,_⟩ := u.act.pass
  rw [← xj]
  exact hx.1 _

theorem Single.classify (u : Single c R V r j p q) :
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

theorem Single.other (u : Single c R V r j p q) (ir : i ≠ r) (ij : i ≠ j) (ik : i ≠ p q) :
    AboveN (debit (base c j q) i) 3 V ↔ ¬AboveN (debit (base c j q) (p q)) 3 V := by
  rw [u.classify i ir ij]
  simp [ik]

#print axioms Single.other
