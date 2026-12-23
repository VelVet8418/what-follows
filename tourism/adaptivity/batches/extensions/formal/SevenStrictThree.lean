import SevenFixed
namespace Transfers.Seven
open Transfers.Six
open Batch
variable {m R D B : Nat} {c : Row m} {r : Fin m} {U V : Int} {next : Nat → Tree m}

theorem strict_tree (size : m = 7) (pos : ∀ i, 0 < c i)
    (lo : U < ↑R-1) (lo' : V < ↑(total c-R)-1)
    (sol : (Tree.ask r next).Solves c R (voteN c 3 3 U V))
    (depth : (Tree.ask r next).Within c R 3) :
    TwoBatchAtMost c R (voteN c 3 3 U V) 4 := by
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
    ⟨run,pos,top,hx.1 r,by omega,by omega,by omega,by omega,by omega,by omega⟩
  exact link.fixed size


theorem strict_three (size : m = 7) (pos : ∀ i, 0 < c i)
    (lo : U < ↑R-1) (lo' : V < ↑(total c-R)-1)
    (ok : AdaptiveAtMost c R (voteN c 3 3 U V) 3) :
    TwoBatchAtMost c R (voteN c 3 3 U V) 4 := by
  obtain ⟨t,sol,len⟩ := ok
  cases t with
  | leaf b =>
    apply two_batch_iff.mpr
    exact ⟨[], fun _ _ => ⟨[],Nat.zero_le _, fun x y hx hy _ _ _ =>
      (sol x hx).symm.trans (sol y hy)⟩⟩
  | ask r next => exact strict_tree size pos lo lo' sol len

#print axioms strict_three
#check strict_three

theorem strict_except_four (size : m = 7) (pos : ∀ i, 0 < c i)
    (lo : U < ↑R-1) (lo' : V < ↑(total c-R)-1)
    (ok : AdaptiveAtMost c R (voteN c 3 3 U V) D) (depth : D ≠ 4) :
    TwoBatchAtMost c R (voteN c 3 3 U V) (D+1) := by
  by_cases small : D ≤ 2
  · exact (depth_two ok small).mono (by omega)
  by_cases big : D ≥ 5
  · exact ExactTotal.ask_all_but_one (by omega) (by omega)
  have eq : D=3 := by omega
  subst D
  exact strict_three size pos lo lo' ok

#print axioms strict_except_four
