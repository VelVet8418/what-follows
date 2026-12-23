import SevenSingle
import SupportBound
namespace Transfers.Six
open Batch
variable {m R q h s u : Nat} {c x y z : Row m} {r j k l i a b t : Fin m} {V : Int}
variable {p : Nat → Fin m} {next : Nat → Tree m}

theorem WideRun.compare (d : WideRun c R V r j p) (qp : 0 < q) (qs : q ≤ s)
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
    exact WideSingle.keep (show WideSingle c R V r j p (q+1) from ⟨d,by omega,as'⟩) aq
  have qt : q ≤ R-3 := by omega
  obtain ⟨pass,first⟩ := d.descend qp qt (by omega) (by omega) aq.pass
  obtain ⟨act,second⟩ := d.bridge (show R-3 > 0 by omega) (by omega) (by omega) pass
  apply (first.trans second).trans
  by_cases ss : s=R-3+1
  · rw [ss]
  have es : s=R-3+1+1 := by omega
  rw [es] at as' ⊢
  exact WideSingle.keep (show WideSingle c R V r j p (R-3+1+1) from ⟨d,by omega,as'⟩) act

theorem WideRun.fixed (d : WideRun c R V r j p) : GoodBranch c R (test c R V) r 0 := by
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



/-- Any number of positive columns at least seven. The peak threshold
    in the first row is its entire total, with an arbitrary other test
    of rank three. No sorting, separation or total bounds are required. -/
theorem three_many (wide : 7 ≤ m) (pos : ∀ i, 0 < c i)
    (tree : AdaptiveAtMost c R (voteN c 3 3 (↑R-1) V) 3) :
    TwoBatchAtMost c R (voteN c 3 3 (↑R-1) V) 4 := by
  apply Classical.byContradiction
  intro loss
  have many (Q : List (Fin m)) (len : Q.length ≤ 4) : ∃ i, i ∉ Q ∧ 2 ≤ c i := by
    apply Classical.byContradiction
    intro no
    have small (i) (hi : i ∉ Q) : c i = 1 := by
      have := pos i
      have : ¬ 2 ≤ c i := fun h => no ⟨i,hi,h⟩
      omega
    exact loss ((two_batch_of_sufficient (DisjointSupport.hide_units small)).mono len)
  apply loss
  obtain ⟨t,sol,depth⟩ := tree
  cases t with
  | leaf b =>
    apply two_batch_iff.mpr
    exact ⟨[],fun _ _ => ⟨[],Nat.zero_le _,fun x y hx hy _ _ _ =>
      (sol x hx).symm.trans (sol y hy)⟩⟩
  | ask r next =>
    apply positive_or_zero_many (by omega) pos sol depth
    obtain ⟨j,p,run⟩ := get_run (by omega) sol depth 0
    exact WideRun.fixed (show WideRun c R V r j p from ⟨run,by omega,pos,wide,many⟩)

theorem three_both {U : Int} (wide : 7 ≤ m) (pos : ∀ i, 0 < c i)
    (tight : U = ↑R-1 ∨ V = ↑(total c-R)-1)
    (tree : AdaptiveAtMost c R (voteN c 3 3 U V) 3) :
    TwoBatchAtMost c R (voteN c 3 3 U V) 4 := by
  rcases tight with h|h
  · subst U
    exact three_many wide pos tree
  subst V
  by_cases bound : R ≤ total c
  · have balance := Nat.add_sub_of_le bound
    exact (reverse_two_batch balance).mpr (three_many wide pos (dual balance tree))
  apply nothing
  intro x hx _
  have le : total x ≤ total c := sum_mono x c _ (fun i _ => hx.1 i)
  have := hx.2
  omega

#print axioms three_many
#print axioms three_both

end Transfers.Six
