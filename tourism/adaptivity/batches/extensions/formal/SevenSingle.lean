import SevenBridge

/-!
# The final one-unit reply without a uniqueness assumption

The final test singles out a failing location. Each other mobile
location has a witness avoiding it. Use that witness one step earlier
to realize every answer at any proposed different final query.
-/
namespace Transfers.Six
open Batch
variable {m R q h s u : Nat} {c x y z : Row m} {r j k l i a b t : Fin m} {V : Int}
variable {p : Nat → Fin m} {W : List (Fin m)}

theorem WideSingle.bad (u : WideSingle c R V r j p q) :
    ¬ AboveN (debit (base c j q) (p q)) 3 V := by
  rintro ⟨L,nd,len,high⟩
  have w : Wit (debit (base c j q) (p q)) V L := ⟨nd,len,high⟩
  obtain ⟨i,_,miss⟩ := untouched (Q := [r,j,p q] ++ L) (List.nodup_finRange m)
    (by have := u.d.wide; rw [List.length_append,List.length_finRange,len]; simp; omega)
  simp at miss
  obtain ⟨ir,ij,ik,out⟩ := miss
  have fail : ¬AboveN (debit (base c j q) i) 3 V :=
    fun h => (u.other ir ij ik).mp h w.above
  exact out (w.critical (Ne.symm ik) (by rw [base_off _ _ (u.d.run.pk _)]; exact u.d.pos _)
    (by rw [base_off _ _ ij]; exact u.d.pos _) fail).1

theorem WideSingle.avoid (u : WideSingle c R V r j p q)
    (ir : i ≠ r) (ij : i ≠ j) (ik : i ≠ p q) :
    ∃ L, Wit (base c j q) V L ∧ i ∉ L ∧ p q ∈ L := by
  obtain ⟨L,nd,len,high⟩ := (u.other ir ij ik).mpr u.bad
  have w : Wit (debit (base c j q) i) V L := ⟨nd,len,high⟩
  obtain ⟨mem,miss,eq,_⟩ := w.critical ik
    (by rw [base_off _ _ ij]; exact u.d.pos _)
    (by rw [base_off _ _ (u.d.run.pk _)]; exact u.d.pos _) u.bad
  exact ⟨L,⟨nd,len,by omega⟩,miss,mem⟩

theorem WideSingle.keep (u : WideSingle c R V r j p (q+1))
    (act : Active c R V r 0 j q) : p q = p (q+1) := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨_,y,_,hy,_,yr,_,yj,_,no⟩ := act
  have fit : q ≤ c j := by rw [← yj]; exact hy.1 j
  have br := u.d.run.pr q
  have bj := u.d.run.pk q
  have size := u.sum
  have sub := sub3 hy u.d.run.kr br bj
  have bound : y (p q) ≤ 2 := by omega
  have contradiction (x) (hx : Feasible c R x) (xr : x r = 0)
      (xj : x j = q) (hit : x (p q) = y (p q)) (yes : test c R V x = true) : False := by
    apply no
    rw [← u.d.run.tree x y hx hy xr yr (xj.trans yj.symm) (by rw [xj,hit])]
    exact yes
  by_cases zero : y (p q) = 0
  · obtain ⟨l,miss,big⟩ := u.d.many [r,j,p q,p (q+1)] (by simp)
    simp at miss
    obtain ⟨lr,lj,lb,lk⟩ := miss
    obtain ⟨L,w,away,_⟩ := u.avoid lr lj lk
    obtain ⟨x,dx⟩ := pack u.d.run.kr lr (Ne.symm lj) (Nat.zero_le _) fit big
      (show 0+q+2=R by omega)
    apply contradiction x dx.ok dx.xr dx.xj ((dx.off bj (Ne.symm lb) br).trans zero.symm)
    apply dx.yes_iff.mpr
    apply (w.mono (y := Transfers.other c x) ?_).above
    intro a ha
    by_cases aj : a = j
    · rw [aj,dx.yj]; simp [base]; omega
    have al : a ≠ l := fun e => away (e ▸ ha)
    rw [dx.idle aj al,base_off _ _ aj]
    simp [base]
  obtain ⟨L,w,away,_⟩ := u.avoid br bj ne
  obtain ⟨l,_,miss⟩ := untouched (Q := [r,j,p q] ++ L) (List.nodup_finRange m)
    (by have := u.d.wide; rw [List.length_append,List.length_finRange,w.len]; simp; omega)
  simp at miss
  obtain ⟨lr,lj,lb,out⟩ := miss
  have := u.d.pos l
  obtain ⟨x,dx⟩ := pack bj lj (Ne.symm lb) fit (hy.1 (p q))
    (show 2-y (p q) ≤ c l by omega) (show q+y (p q)+(2-y (p q))=R by omega)
  apply contradiction x dx.ok (dx.off br.symm (Ne.symm lr) u.d.run.kr.symm) dx.xr dx.xj
  apply dx.yes_iff.mpr
  apply (w.mono (y := Transfers.other c x) ?_).above
  intro a ha
  have ab : a ≠ p q := fun e => away (e ▸ ha)
  have al : a ≠ l := fun e => out (e ▸ ha)
  rw [dx.idle ab al]
  unfold base
  split <;> omega

#print axioms WideSingle.keep
