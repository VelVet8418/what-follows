import SevenTight
import SevenStrictThree
import ThreeBySize

/-!
# The remaining seven-column case

Capacities are sorted and positive. A two-query loss would force both
thresholds strictly below the respective row totals, and both costs
would then be determined. The caps U,V in voteN are strict.
-/
namespace Transfers.Seven
open Batch
variable {R D B : Nat} {c : Row 7} {U V : Int}

theorem residual (o : SevenTight.Ordered c)
    (seq : AdaptiveMinimum c R (voteN c 3 3 U V) D)
    (bat : TwoBatchMinimum c R (voteN c 3 3 U V) B)
    (loss : D+2 ≤ B) :
    D = 4 ∧ B = 6 ∧ U < ↑R-1 ∧ V < ↑(total c-R)-1 := by
  have tight : ¬ (U = ↑R-1 ∨ V = ↑(total c-R)-1) := by
    intro h
    have := SevenTight.tight_gap o h seq bat
    omega
  have yes : ∃ x, Feasible c R x ∧ voteN c 3 3 U V x = true := by
    apply Classical.byContradiction
    intro no
    have miss : TwoBatchAtMost c R (voteN c 3 3 U V) 0 :=
      Six.nothing (fun x hx ok => no ⟨x,hx,ok⟩)
    have := bat.2 _ miss
    omega
  obtain ⟨x,hx,ok⟩ := yes
  obtain ⟨⟨a,na,_,ua⟩,⟨b,nb,_,vb⟩⟩ := voteN_true.mp ok
  have xa := subtotal_le na x
  have xb := subtotal_le nb (other c x)
  have tx := hx.2
  have ty := (other_feasible hx).2
  have lo : U < ↑R-1 := by omega
  have hi : V < ↑(total c-R)-1 := by omega
  have depth : D = 4 := by
    apply Classical.byContradiction
    intro bad
    have := bat.2 _ (strict_except_four rfl o.pos lo hi seq.1 bad)
    omega
  have upper : TwoBatchAtMost c R (voteN c 3 3 U V) 6 :=
    ExactTotal.ask_all_but_one (by omega) (by omega)
  have := bat.2 _ upper
  exact ⟨depth,by omega,lo,hi⟩

#print axioms residual
end Transfers.Seven
