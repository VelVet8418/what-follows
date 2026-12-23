import SixDescent
namespace Transfers.Six
open Batch
variable {m R q h s u : Nat} {c x y : Row m} {r j k l i a b t : Fin m} {V : Int}
variable {p : Nat → Fin m}

theorem four_out {W : List (Fin m)} (len : W.length = 3)
    (ia : i ≠ a) (ib : i ≠ b) (it : i ≠ t) (ab : a ≠ b) (at' : a ≠ t) (bt : b ≠ t)
    (hi : i ∈ W) (ha : a ∈ W) (hb : b ∈ W) (ht : t ∈ W) : False := by
  have := List.Nodup.length_le_of_subset (l₁ := [i,a,b,t]) (l₂ := W)
    (by simp [ia,ib,it,ab,at',bt]) (by simp [hi,ha,hb,ht])
  simp [len] at this

theorem Wit.full_sum {W : List (Fin m)} (w : Wit x V W)
    (ia : i ≠ a) (ib : i ≠ b) (ab : a ≠ b) (hi : i ∈ W) (ha : a ∈ W) (hb : b ∈ W) :
    V < ↑(x i+x a+x b) := by
  have sub : W ⊆ [i,a,b] := by
    intro t ht
    by_cases e : t ∈ [i,a,b]
    · exact e
    simp at e
    exact False.elim (four_out w.len e.1 e.2.1 e.2.2 ia ib ab ht hi ha hb)
  have pe := (List.perm_ext_iff_of_nodup w.nd (show [i,a,b].Nodup by simp [ia,ib,ab])).mpr
    (by intro t; exact ⟨fun h => sub h, by simp; rintro (rfl|rfl|rfl) <;> assumption⟩)
  have high := w.high
  rw [(pe.map x).sum_nat] at high
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at high
  omega

theorem Empty.below (d : Empty c R V r j p) (qp : 0 < q) (sum : q+3=R)
    (dx : Pack c R j q l 2 i 1 x) (lr : l ≠ r) (ir : i ≠ r) (lk : l ≠ p q) :
    test c R V x ≠ true := by
  intro yes
  have lo := d.lower dx.ok (dx.off lr.symm ir.symm d.run.kr.symm) dx.xr qp (by omega) yes
  by_cases e : p q = i
  · rw [e,dx.xk] at lo; omega
  rw [dx.off lk.symm e (d.run.pk q)] at lo
  omega

theorem Empty.all_other (d : Empty c R V r j p) (qp : 0 < q) (sum : q+3=R)
    (dx : Pack c R r 0 j (q+1) l 2 x) (lk : l ≠ p q)
    {W : List (Fin m)} (w : Wit (other c x) V W)
    (ir : i ≠ r) (ij : i ≠ j) (il : i ≠ l) : i ∈ W := by
  have old : Pack c R l 2 j (q+1) i 0 x :=
    ⟨dx.ok,dx.jk,il,ij.symm,dx.xk,dx.xj,dx.off ij il ir,by omega⟩
  have hj := dx.ok.1 j
  have hl := dx.ok.1 l
  rw [dx.xj] at hj
  rw [dx.xk] at hl
  obtain ⟨y,dy⟩ := pack dx.jk.symm ij il.symm (show q ≤ c j by omega)
    hl (d.pos i) (show q+2+1=R by omega)
  exact (old.down dy.cycle.exchange (by omega) w
    (d.below qp sum dy dx.kr ir lk)).1

theorem Empty.cannot (d : Empty c R V r j p) (qp : 0 < q) (sum : q+3=R)
    (dx : Pack c R r 0 j (q+1) l 2 x) (lk : l ≠ p q)
    (br : b ≠ r) (bj : b ≠ j) (bk : b ≠ p q) (bl : b ≠ l)
    (ir : i ≠ r) (ij : i ≠ j) (ik : i ≠ p q) (il : i ≠ l) (ib : i ≠ b)
    (le : c i < c l) (yes : test c R V x = true) : False := by
  obtain ⟨W,w⟩ := dx.witness yes
  have mem := fun i => d.all_other (i := i) qp sum dx lk w
  have hi := mem i ir ij il
  have hb := mem b br bj bl
  have hk := mem _ (d.run.pr q) (d.run.pk q) lk.symm
  have hj := dx.ok.1 j
  have hl := dx.ok.1 l
  rw [dx.xj] at hj
  rw [dx.xk] at hl
  by_cases big : 3 ≤ c l
  · obtain ⟨y,dy⟩ := pack dx.jr dx.kr dx.jk (Nat.zero_le _) (show q ≤ c j by omega)
      big (show 0+q+3=R by omega)
    have bad : test c R V y ≠ true := by
      intro good
      have lo := d.lower dy.ok dy.xr dy.xj qp (by omega) good
      rw [dy.off (d.run.pk q) lk.symm (d.run.pr q)] at lo
      omega
    have meml := (dx.down dy (by omega) w bad).1
    exact four_out w.len il.symm bl.symm lk ib ik bk meml hi hb hk
  have high := w.full_sum ib ik bk hi hb hk
  obtain ⟨y,dy⟩ := pack dx.jk.symm ij il.symm (show q ≤ c j by omega)
    hl (d.pos i) (show q+2+1=R by omega)
  apply d.below qp sum dy dx.kr ir lk
  apply dy.yes br.symm (d.run.pr q).symm bk
  have xr := dx.xr
  have xi := dx.off ij il ir
  have xb := dx.off bj bl br
  have xk := dx.off (d.run.pk q) lk.symm (d.run.pr q)
  have yr := dy.off dx.kr.symm ir.symm dx.jr.symm
  have yb := dy.off bl ib.symm bj
  have yk := dy.off lk.symm ik.symm (d.run.pk q)
  have := d.pos r
  simp only [other,xi,xb,xk,yr,yb,yk] at high ⊢
  omega

#print axioms Empty.cannot



theorem Empty.ordered (d : Empty c R V r j p) (k b : Fin m) :
    ∃ l i, l ≠ r ∧ l ≠ j ∧ l ≠ k ∧ l ≠ b ∧
      i ≠ r ∧ i ≠ j ∧ i ≠ k ∧ i ≠ b ∧ i ≠ l ∧ c i < c l := by
  have := d.size
  obtain ⟨l,_,ml⟩ := untouched (Q := [r,j,k,b]) (List.nodup_finRange m) (by simp; omega)
  obtain ⟨i,_,mi⟩ := untouched (Q := [r,j,k,b,l]) (List.nodup_finRange m) (by simp; omega)
  simp at ml mi
  obtain ⟨lr,lj,lk,lb⟩ := ml
  obtain ⟨ir,ij,ik,ib,il⟩ := mi
  have := d.unique i l ir lr il
  by_cases le : c i < c l
  · exact ⟨l,i,lr,lj,lk,lb,ir,ij,ik,ib,il,le⟩
  exact ⟨i,l,ir,ij,ik,ib,lr,lj,lk,lb,Ne.symm il,by omega⟩

theorem Empty.connect (d : Empty c R V r j p) (qp : 0 < q) (sum : q+3=R)
    (fit : q+1 ≤ c j) (pass : Pass c R V r j q) : p (q+1) = p q := by
  obtain ⟨y,a,ar,dy,yes⟩ := d.step qp (show 2 ≥ 2 by omega) (by omega) fit pass
  apply Classical.byContradiction
  intro ne
  obtain ⟨l,i,lr,lj,lk,lb,ir,ij,ik,ib,il,le⟩ := d.ordered (p q) (p (q+1))
  have := d.pos i
  obtain ⟨x,dx⟩ := pack d.run.kr lr lj.symm (Nat.zero_le _) fit (show 2 ≤ c l by omega)
    (show 0+(q+1)+2=R by omega)
  apply d.cannot qp sum dx lk (d.run.pr _) (d.run.pk _) ne lb.symm ir ij ik il ib le
  have ay : y (p (q+1)) = 0 := by
    by_cases e : p (q+1) = a
    · rw [e,dy.xk]
    exact dy.off ne e (d.run.pk _)
  rw [← d.run.tree y x dy.ok dx.ok (dy.off (d.run.pr _).symm ar.symm d.run.kr.symm)
    dx.xr (dy.xr.trans dx.xj.symm) (by
      rw [dy.xr,ay,dx.off (d.run.pk _) lb.symm (d.run.pr _)])]
  exact yes

#print axioms Empty.connect
