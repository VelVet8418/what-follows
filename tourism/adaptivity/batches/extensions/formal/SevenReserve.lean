import ThirdTargets

/-!
# Excluding a reserve interval at any pair

Use the third-position adversary even if the fixed pair is not leading.
At depth d in seven columns, d other large enough positions suffice.
Thresholds are inclusive. The public second peak threshold is V.
-/
namespace Transfers.SevenTight

open ThirdPosition

variable {R d K b : Nat} {V : Int} {c : Row 7}
variable {E W : List (Fin 7)} {i j : Fin 7}

theorem reserve_interval
    (pos : ∀ l, 0 < c l) (mass : 6 ≤ R)
    (left : 2 ≤ c i) (right : 2 ≤ c j)
    (nd : (i :: j :: E).Nodup) (size : E.length = d)
    (low : 2 ≤ d) (high : d ≤ 4)
    (spare : 2 ≤ b) (room : ∀ p ∈ E, b ≤ c p)
    (nw : W.Nodup) (len : W.length = 3) (hi : i ∉ W) (hj : j ∉ W)
    (deficit : ↑(W.map c).sum - V = (↑R : Int) + K - c i - c j)
    (tree : AdaptiveAtMost c R (voteN c 3 3 (↑R - 1) (V - 1)) d) :
    R + K ≤ c i + c j + 1 ∨ c i + c j + b < R := by
  apply Decidable.byContradiction
  intro contra
  have bounds := not_or.mp contra
  let w := max 2 (R - (c i + c j))
  let a := min (c i) (R-w-2)
  let t := R-w-a
  have ww : 2 ≤ w ∧ w ≤ b := by unfold w; omega
  have slack : V - 1 + ↑w < (↑(W.map c).sum : Int) := by unfold w; omega
  have aa : 2 ≤ a ∧ a ≤ c i := by unfold a w; omega
  have tt : 2 ≤ t ∧ t ≤ c j := by unfold t a w; omega
  have sum : a+t+w = R := by unfold t a w; omega
  have good : Test c R 3 (V-1) i j a t w E := by
    refine ⟨pos,nd,aa.1,tt.1,ww.1,?_⟩
    intro p hp
    exact viable nd hp aa.2 tt.2 (Nat.le_trans ww.2 (room p hp)) sum nw len hi hj slack
  have bad := good.lower (by omega) (by omega) tree
  simp only [List.length_cons] at bad
  omega

#print axioms reserve_interval

end Transfers.SevenTight
