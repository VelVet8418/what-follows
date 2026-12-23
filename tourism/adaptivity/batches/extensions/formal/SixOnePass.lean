import SixOneFail
namespace Transfers.Six
open Batch
variable {m R q h s u : Nat} {c x y z : Row m} {r j k l i a b t : Fin m} {V : Int}
variable {p : Nat → Fin m} {W : List (Fin m)}

theorem peak_bound (w : Wit x V W) (ab : a ≠ b) (ai : a ≠ i) (bi : b ≠ i)
    (ca : x a ≤ h) (cb : x b ≤ s) (ci : x i ≤ u)
    (rest : ∀ t, t ≠ a → t ≠ b → t ≠ i → x t ≤ min h (min s u)) : V < ↑(h+s+u) := by
  let d := min h (min s u)
  let ex : Row m := fun t => x t - d
  have off : ∀ t, t ∉ [a,b,i] → ex t = 0 := by
    intro t miss
    simp at miss
    exact Nat.sub_eq_zero_of_le (rest t miss.1 miss.2.1 miss.2.2)
  have bound (L : List (Fin m)) : (L.map x).sum ≤ L.length*d + (L.map ex).sum := by
    induction L with
    | nil => simp
    | cons t L ih =>
      simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.succ_mul]
      have step : ex t = x t - d := rfl
      omega
  have lim := bound W
  rw [w.len] at lim
  have upper := subtotal_le w.nd ex
  rw [total_supported (by simp [ab,ai,bi]) off] at upper
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,ex] at upper
  have dh : d ≤ h := Nat.min_le_left _ _
  have ds : d ≤ s := Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
  have du : d ≤ u := Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
  have := w.high
  have e : (W.map ex).sum = (W.map fun t => x t - d).sum := rfl
  omega

theorem Empty.split_one (d : Empty c R V r j p) (sum : q+2=R)
    (kr : k ≠ r) (kj : k ≠ j) (bk : p q ≠ k) (small : c k < c (p q))
    (pass : Pass c R V r j q) :
    ∃ y, Feasible c R y ∧ y r=0 ∧ y j=q ∧ y (p q) ≤ 1 ∧ test c R V y = true := by
  obtain ⟨x,hx,xr,xj,yes⟩ := pass
  by_cases fit : x (p q) ≤ 1
  · exact ⟨x,hx,xr,xj,fit,yes⟩
  have br := d.run.pr q
  have bj := d.run.pk q
  have sub := sub3 hx bj kj bk.symm
  have dx : Pack c R j q (p q) 2 k 0 x := ⟨hx,bj,kj,bk,xj,by omega,by omega,by omega⟩
  obtain ⟨y,dy⟩ := pack bj kj bk (show q ≤ c j by rw [← xj]; exact hx.1 _)
    (d.pos _) (d.pos _) (show q+1+1=R by omega)
  refine ⟨y,dy.ok,dy.off br.symm kr.symm d.run.kr.symm,dy.xr,by rw [dy.xj]; omega,?_⟩
  have cb := hx.1 (p q)
  have ck := d.pos k
  apply dy.yes_iff.mpr
  apply carry (dx.yes_iff.mp yes) bk.symm _ (.inr ?_) _ _
  · rw [dx.yk,dx.yj,dy.yk,dy.yj]; omega
  · rw [dx.yk,dy.yj]; omega
  · rw [dx.yj,dy.yj]; omega
  intro t tk tb
  rw [dx.idle tb tk,dy.idle tb tk]
  exact Nat.le_refl _

theorem Single.pass_case (u : Single c R V r j p (q+1))
    (good : AboveN (debit (base c j (q+1)) (p (q+1))) 3 V)
    (pass : Pass c R V r j q) : p q = p (q+1) := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨l,i,lr,lj,lk,lb,ir,ij,ik,ib,il,lt⟩ := u.d.ordered (p (q+1)) (p q)
  have kr := u.d.run.pr (q+1)
  have kj := u.d.run.pk (q+1)
  have br := u.d.run.pr q
  have bj := u.d.run.pk q
  obtain ⟨W,nd,len,high⟩ := good
  let z := base c j (q+1)
  have w : Wit (debit z (p (q+1))) V W := ⟨nd,len,high⟩
  have required (a : Fin m) (ar : a ≠ r) (aj : a ≠ j) (ak : a ≠ p (q+1)) :
      a ∈ W ∧ p (q+1) ∉ W ∧ ↑(W.map z).sum = V+1 ∧ ∀ t, t ∉ W → z t < c a := by
    have za : z a = c a := base_off _ _ aj
    have zk : z (p (q+1)) = c (p (q+1)) := base_off _ _ kj
    have bad : ¬AboveN (debit z a) 3 V := fun h => (u.other ar aj ak).mp h w.above
    rw [← za]
    exact w.critical ak.symm (by rw [zk]; exact u.d.pos _) (by rw [za]; exact u.d.pos _) bad
  obtain ⟨hl,mk,totalL,outL⟩ := required l lr lj lk
  obtain ⟨hi,_,_,outI⟩ := required i ir ij ik
  obtain ⟨hb,_,_,outB⟩ := required _ br bj ne
  have small := outB _ mk
  have zk : z (p (q+1)) = c (p (q+1)) := base_off _ _ kj
  rw [zk] at small
  have sum : q+2=R := by have := u.sum; omega
  obtain ⟨x,hx,xr,xj,unit,yes⟩ := u.d.split_one sum kr kj ne small pass
  have := u.d.pos i
  have jq := u.fit
  obtain ⟨y,dy⟩ := pack bj lj lb.symm (show q ≤ c j by omega) (hx.1 (p q))
    (show 2-x (p q) ≤ c l by omega) (show q+x (p q)+(2-x (p q))=R by omega)
  have yy : test c R V y = true := by
    rw [← u.d.run.tree x y hx dy.ok xr (dy.off br.symm lr.symm u.d.run.kr.symm)
      (xj.trans dy.xr.symm) (by rw [xj,dy.xj])]
    exact yes
  obtain ⟨U,wy⟩ := dy.witness yy
  have lower := peak_bound (h := c l-1) (s := c (p q)) (u := c i) wy lb il.symm ib.symm
    (by rw [dy.yk]; omega) (by rw [dy.yj]; omega) (Nat.sub_le _ _) (by
      intro t tl tb ti
      have miss : t ∉ W := fun ht => four_out len tl tb ti lb il.symm ib.symm ht hl hb hi
      have tL := outL t miss
      have tB := outB t miss
      have tI := outI t miss
      by_cases tj : t = j
      · subst t
        have zz : z j = c j-(q+1) := by simp [z,base]
        simp only [Transfers.other,dy.xr]
        omega
      have zz : z t = c t := base_off _ _ tj
      simp only [Transfers.other]
      omega)
  have upper := debit_bound (z := z) (show ¬AboveN (debit z l) 3 V from
    fun h => (u.other lr lj lk).mp h w.above) lb il.symm ib.symm
  have zl : z l = c l := base_off _ _ lj
  have zb : z (p q) = c (p q) := base_off _ _ bj
  have zi : z i = c i := base_off _ _ ij
  rw [zl,zb,zi] at upper
  omega

#print axioms Single.pass_case
