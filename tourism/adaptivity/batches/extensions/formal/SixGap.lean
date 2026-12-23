import StrictFixed
namespace Transfers.Six
open Batch
variable {m R D B : Nat} {c : Row m} {r : Fin m} {U V : Int} {next : Nat → Tree m}

theorem strict_tree (size : m = 6) (pos : ∀ i, 0 < c i)
    (lo : U < ↑R-1) (lo' : V < ↑(total c-R)-1)
    (sol : (Tree.ask r next).Solves c R (voteN c 3 3 U V))
    (depth : (Tree.ask r next).Within c R 3) :
    TwoBatchAtMost c R (voteN c 3 3 U V) 4 := by
  by_cases tie : ∃ i l, i ≠ r ∧ l ≠ r ∧ i ≠ l ∧ c i = c l
  · obtain ⟨i,l,ir,lr,il,eq⟩ := tie
    exact TwoRoots.six_columns size pos ir lr il eq sol depth
  have unique : ∀ i l, i ≠ r → l ≠ r → i ≠ l → c i ≠ c l :=
    fun i l ir lr il eq => tie ⟨i,l,ir,lr,il,eq⟩
  apply branches_batch (r := r)
  intro x hx
  obtain ⟨j,p,run⟩ := get_run (by omega) sol depth (x r)
  obtain ⟨A,top⟩ := get_top c (by omega) r j
  have xr := subtotal_le (E := [r]) (by simp) x
  have yr := subtotal_le (E := [r]) (by simp) (other c x)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil, Nat.add_zero,
    hx.2,(other_feasible hx).2] at xr yr
  change c r-x r ≤ total c-R at yr
  have le : total x ≤ total c := sum_mono x c _ (fun i _ => hx.1 i)
  have := hx.2
  have link : Strict.Link c R U V r (x r) j A p ((R : Int)-U-1).toNat
      ((↑(total c-R) : Int)-V-1).toNat (R-x r) (total c-R-(c r-x r)) :=
    ⟨run,pos,unique,top,hx.1 r,by omega,by omega,by omega,by omega,by omega,by omega⟩
  exact link.fixed size

/-- For six arbitrary capacities a two-batch certificate costs at most one
    more query than an adaptive certificate for the two top-three tests. -/
theorem six (size : m = 6) (ok : AdaptiveAtMost c R (voteN c 3 3 U V) D) :
    TwoBatchAtMost c R (voteN c 3 3 U V) (D+1) := by
  by_cases large : ↑R-1 ≤ U ∨ ↑(total c-R)-1 ≤ V
  · exact tight size large ok
  exact reduce size ok (fun _ _ pos sol dep => strict_tree size pos (by omega) (by omega) sol dep)

/-- The six-column gap theorem for the original full integer slice. -/
theorem gap (size : m = 6)
    (ha : AdaptiveMinimum c R (voteN c 3 3 U V) D)
    (hb : TwoBatchMinimum c R (voteN c 3 3 U V) B) : D ≤ B ∧ B ≤ D+1 :=
  ⟨ha.2 _ (adaptive_of_two_batch hb.1),hb.2 _ (six size ha.1)⟩

#print axioms strict_tree
#print axioms six
#print axioms gap
