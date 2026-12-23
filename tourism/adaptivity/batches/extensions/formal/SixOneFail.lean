import SixSingle
namespace Transfers.Six
open Batch

variable {m R q h s u : Nat} {c x y z : Row m} {r j k l i a b t : Fin m} {V : Int}
variable {p : Nat → Fin m} {W : List (Fin m)}

theorem debit_bound (bad : ¬AboveN (debit z k) 3 V)
    (ia : i ≠ a) (ib : i ≠ b) (ab : a ≠ b) : ↑(z i+z a+z b) ≤ V+1 := by
  have le : ↑(debit z k i+debit z k a+debit z k b) ≤ V :=
    Int.le_of_not_gt (fun high => bad (triple ia ib ab high))
  by_cases ik : i = k
  · subst i; simp [debit,ia.symm,ib.symm] at le; omega
  by_cases ak : a = k
  · subst a; simp [debit,ia,ab.symm] at le; omega
  by_cases bk : b = k
  · subst b; simp [debit,ib,ab] at le; omega
  simp [debit,ik,ak,bk] at le
  omega

theorem Wit.dominates (w : Wit z V W) (bad : ¬AboveN (debit z k) 3 V)
    (hi : i ∈ W) (miss : t ∉ W) : z t ≤ z i := by
  obtain ⟨a,b,_,_,ab,ha,hb,sum⟩ := w.split hi
  have ta : t ≠ a := fun e => miss (e ▸ ha)
  have tb : t ≠ b := fun e => miss (e ▸ hb)
  have := debit_bound bad ta tb ab
  have := w.high
  omega

theorem Single.mandatory (u : Single c R V r j p q)
    (bad : ¬AboveN (debit (base c j q) (p q)) 3 V) :
    V < ↑(c (p q) + c r + (c j-q)) := by
  let k := p q
  have kr := u.d.run.pr q
  have kj := u.d.run.pk q
  obtain ⟨a,ar,aj,ak⟩ := spare u.d.size r j k
  obtain ⟨l,hl,ge⟩ := ExactTotal.extreme c (fun x y => y ≤ x) (fun _ _ => Nat.le_total _ _)
    (fun ij jk => Nat.le_trans jk ij) (U := rest (List.finRange m) r j k)
    ⟨a,(mem_rest (List.nodup_finRange m)).mpr ⟨List.mem_finRange _,ar,aj,ak⟩⟩
  obtain ⟨_,lr,lj,lk⟩ := (mem_rest (List.nodup_finRange m)).mp hl
  obtain ⟨W,nd,len,high⟩ := (u.other lr lj lk).mpr bad
  have w : Wit (debit (base c j q) l) V W := ⟨nd,len,high⟩
  obtain ⟨hk,ml,eq,_⟩ := w.critical lk (by rw [base_off _ _ lj]; exact u.d.pos _)
    (by rw [base_off _ _ kj]; exact u.d.pos _) bad
  have w' : Wit (base c j q) V W := ⟨nd,len,by omega⟩
  have sub : W ⊆ [k,r,j] := by
    intro i hi
    by_cases e : i ∈ [k,r,j]
    · exact e
    simp at e
    have cap := ge i ((mem_rest (List.nodup_finRange m)).mpr
      ⟨List.mem_finRange _,e.2.1,e.2.2,e.1⟩)
    have le := w'.dominates bad hi ml
    rw [base_off _ _ lj,base_off _ _ e.2.2] at le
    have ne : i ≠ l := fun h => ml (h ▸ hi)
    exact False.elim (u.d.unique i l e.2.1 lr ne (by omega))
  have hr : r ∈ W := by
    apply Classical.byContradiction
    intro miss
    have le := nd.length_le_of_subset (l₂ := [k,j]) (by
      intro i hi
      have mem := sub hi
      simp at mem
      rcases mem with h|h|h
      · simp [h]
      · exact False.elim (miss (h ▸ hi))
      simp [h])
    simp [len] at le
  have hj : j ∈ W := by
    apply Classical.byContradiction
    intro miss
    have le := nd.length_le_of_subset (l₂ := [k,r]) (by
      intro i hi
      have mem := sub hi
      simp at mem
      rcases mem with h|h|h
      · simp [h]
      · simp [h]
      exact False.elim (miss (h ▸ hi)))
    simp [len] at le
  have high' := w'.full_sum kr kj u.d.run.kr.symm hk hr hj
  rw [base_off _ _ kj,base_off _ _ u.d.run.kr.symm] at high'
  simpa only [base,ite_true] using high'

theorem Single.fail_case (u : Single c R V r j p (q+1))
    (bad : ¬AboveN (debit (base c j (q+1)) (p (q+1))) 3 V)
    (act : Active c R V r 0 j q) : p q = p (q+1) := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨_,y,_,hy,_,yr,_,yj,_,no⟩ := act
  obtain ⟨l,i,lr,lj,lk,lb,_,_,_,_,_,lt⟩ := u.d.ordered (p (q+1)) (p q)
  have := u.d.pos i
  have := u.sum
  have := u.fit
  have bp := u.d.run.pr q
  have bj := u.d.run.pk q
  have sub := sub3 hy u.d.run.kr bp bj
  obtain ⟨x,dx⟩ := pack bj lj lb.symm (show q ≤ c j by omega) (hy.1 (p q))
    (show 2-y (p q) ≤ c l by omega) (show q+y (p q)+(2-y (p q))=R by omega)
  have kr := u.d.run.pr (q+1)
  have kj := u.d.run.pk (q+1)
  have xr := dx.off bp.symm lr.symm u.d.run.kr.symm
  have xk := dx.off (Ne.symm ne) lk.symm kj
  apply no
  rw [← u.d.run.tree x y dx.ok hy xr yr (dx.xr.trans yj.symm) (by rw [dx.xr,dx.xj])]
  apply dx.yes kr kj u.d.run.kr.symm
  have := u.mandatory bad

  simp only [Transfers.other,xk,xr,dx.xr]
  omega

#print axioms Single.fail_case
