import SixOnePass
namespace Transfers.Six
open Batch
variable {m R q h s u : Nat} {c x y z : Row m} {r j k l i a b t : Fin m} {V : Int}
variable {p : Nat → Fin m} {next : Nat → Tree m}

theorem Empty.bridge (d : Empty c R V r j p) (qp : 0 < q) (sum : q+3=R)
    (fit : q+1 ≤ c j) (pass : Pass c R V r j q) :
    Active c R V r 0 j (q+1) ∧ p q = p (q+1) := by
  obtain ⟨y,a,ar,dy,yes⟩ := d.step qp (show 2 ≥ 2 by omega) (by omega) fit pass
  obtain ⟨l,i,lr,lj,lk,_,ir,ij,ik,_,il,lt⟩ := d.ordered (p q) (p q)
  have := d.size
  obtain ⟨b,_,miss⟩ := untouched (Q := [r,j,p q,l,i]) (List.nodup_finRange m) (by simp; omega)
  simp at miss
  obtain ⟨br,bj,bk,bl,bi⟩ := miss
  have := d.pos i
  obtain ⟨x,dx⟩ := pack d.run.kr lr lj.symm (Nat.zero_le _) fit (show 2 ≤ c l by omega)
    (show 0+(q+1)+2=R by omega)
  have bad := d.cannot qp sum dx lk br bj bk bl ir ij ik il (Ne.symm bi) lt
  exact ⟨⟨y,x,dy.ok,dx.ok,dy.off (d.run.pr _).symm ar.symm d.run.kr.symm,
    dx.xr,dy.xr,dx.xj,yes,bad⟩,(d.connect qp sum fit pass).symm⟩

theorem Empty.last (d : Empty c R V r j p) (sum : q+2=R)
    (act : Active c R V r 0 j q) (unit : Active c R V r 0 j (q+1)) :
    p q = p (q+1) := by
  have one : Single c R V r j p (q+1) := ⟨d,by omega,unit⟩
  by_cases yes : AboveN (debit (base c j (q+1)) (p (q+1))) 3 V
  · exact one.pass_case yes act.pass
  exact one.fail_case yes act

theorem Empty.compare (d : Empty c R V r j p) (qp : 0 < q) (qs : q ≤ s)
    (aq : Active c R V r 0 j q) (as' : Active c R V r 0 j s) : p q = p s := by
  have room := Active.room d.run as'
  have fit : s ≤ c j := by
    obtain ⟨x,hx,_,xj,_⟩ := as'.pass
    rw [← xj]
    exact hx.1 _
  by_cases eq : q = s
  · rw [eq]
  by_cases large : s+3 ≤ R
  · exact (d.descend qp qs large fit aq.pass).2
  by_cases two : q+2=R
  · have es : s=q+1 := by omega
    subst s
    exact d.last two aq as'
  have qt : q ≤ R-3 := by omega
  obtain ⟨pass,first⟩ := d.descend qp qt (by omega) (by omega) aq.pass
  obtain ⟨act,second⟩ := d.bridge (show R-3 > 0 by omega) (by omega) (by omega) pass
  apply (first.trans second).trans
  by_cases ss : s=R-3+1
  · rw [ss]
  have es : s=R-3+1+1 := by omega
  rw [es] at as' ⊢
  exact d.last (by omega) act as'

theorem Empty.fixed (d : Empty c R V r j p) : GoodBranch c R (test c R V) r 0 := by
  obtain ⟨k,all⟩ : ∃ k, ∀ q, 0 < q → Active c R V r 0 j q → p q = k := by
    by_cases live : ∃ s, 0 < s ∧ Active c R V r 0 j s
    · obtain ⟨s,sp,act⟩ := live
      refine ⟨p s,?_⟩
      intro q qp aq
      rcases Nat.le_total q s with le|le
      · exact d.compare qp le aq act
      exact (d.compare sp le act aq).symm
    exact ⟨j,fun q qp a => False.elim (live ⟨q,qp,a⟩)⟩
  refine ⟨[j,p 0,k],by simp,?_⟩
  intro x y hx hy xr yr same
  have eq := same j (by simp)
  by_cases pair : test c R V x = test c R V y
  · exact pair
  have act : Active c R V r 0 j (x j) := by
    by_cases yes : test c R V x = true
    · exact ⟨x,y,hx,hy,xr,yr,rfl,eq.symm,yes,fun e => pair (yes.trans e.symm)⟩
    have good : test c R V y = true := by
      cases fy : test c R V y <;> simp_all
    exact ⟨y,x,hy,hx,yr,xr,eq.symm,rfl,good,yes⟩
  apply d.run.tree x y hx hy xr yr eq
  by_cases e : x j = 0
  · rw [e]; exact same _ (by simp)
  rw [all _ (Nat.pos_of_ne_zero e) act]
  exact same _ (by simp)

theorem empty_root (size : 6 ≤ m) (pos : ∀ i, 0 < c i)
    (unique : ∀ i l, i ≠ r → l ≠ r → i ≠ l → c i ≠ c l)
    (sol : (Tree.ask r next).Solves c R (voteN c 3 3 (↑R-1) V))
    (depth : (Tree.ask r next).Within c R 3) :
    GoodBranch c R (voteN c 3 3 (↑R-1) V) r 0 := by
  obtain ⟨j,p,run⟩ := get_run size sol depth 0
  exact Empty.fixed (show Empty c R V r j p from ⟨run,size,pos,unique⟩)

/-- Full six-column exact first-row theorem at depth at most three. -/
theorem tight_tree (size : m = 6) (pos : ∀ i, 0 < c i)
    (sol : (Tree.ask r next).Solves c R (voteN c 3 3 (↑R-1) V))
    (depth : (Tree.ask r next).Within c R 3) :
    TwoBatchAtMost c R (voteN c 3 3 (↑R-1) V) 4 := by
  by_cases tie : ∃ i l, i ≠ r ∧ l ≠ r ∧ i ≠ l ∧ c i = c l
  · obtain ⟨i,l,ir,lr,il,eq⟩ := tie
    exact TwoRoots.six_columns size pos ir lr il eq sol depth
  have unique : ∀ i l, i ≠ r → l ≠ r → i ≠ l → c i ≠ c l :=
    fun i l ir lr il eq => tie ⟨i,l,ir,lr,il,eq⟩
  exact positive_or_zero size pos sol depth (empty_root (by omega) pos unique sol depth)

#print axioms empty_root
#print axioms tight_tree
