import NineSupports
import TwoBatch

/-!
# Reading the ledger one column at a time

Ask A. If it is zero, read B and C. A combined reply of nine directs
the last two questions to F and G. Otherwise read D and E. When A is
positive, the four remaining questions go to D, E, F and G.
-/
namespace Transfers.Nine

private def short (b c f g : Nat) : Bool :=
  decide (b + c + f = 11 ∨ b + c + g = 11)

private def long (b c d e : Nat) : Bool :=
  decide (b + d + e = 11 ∨ c + d + e = 11 ∨ (b + c = 10 ∧ d + e = 0))

private def positive (a d e f g : Nat) : Bool :=
  decide (a + d + e = 11 ∨ a + d + f = 11 ∨ a + d + g = 11 ∨
          a + e + f = 11 ∨ a + e + g = 11)

def test (x : Row 9) : Bool :=
  if x 0 = 0 then
    if x 1 + x 2 = 9 then short (x 1) (x 2) (x 5) (x 6)
    else long (x 1) (x 2) (x 3) (x 4)
  else positive (x 0) (x 3) (x 4) (x 5) (x 6)

theorem result_eq {x : Row 9} (ok : OK x) : result x = test x := by
  rw [Bool.eq_iff_iff,classify ok]
  have total : x 0 + (x 1 + (x 2 + (x 3 + (x 4 + (x 5 + (x 6 + (x 7 + x 8))))))) = 11 := by
    have t := ok.2
    rw [Transfers.total,show List.finRange 9 = [0,1,2,3,4,5,6,7,8] by decide] at t
    simpa using t
  have h0 : x 0 ≤ 6 := ok.1 0
  have h1 : x 1 ≤ 5 := ok.1 1
  have h2 : x 2 ≤ 5 := ok.1 2
  have h3 : x 3 ≤ 3 := ok.1 3
  have h4 : x 4 ≤ 3 := ok.1 4
  have h5 : x 5 ≤ 2 := ok.1 5
  have h6 : x 6 ≤ 2 := ok.1 6
  have h7 : x 7 ≤ 1 := ok.1 7
  have h8 : x 8 ≤ 1 := ok.1 8
  simp [Good,supports]
  unfold test
  split
  · split
    · simp only [short,decide_eq_true_eq]
      omega
    · simp only [long,decide_eq_true_eq]
      omega
  · simp only [positive,decide_eq_true_eq]
    omega

def plan : Tree 9 :=
  .ask 0 fun a =>
    if a = 0 then
      .ask 1 fun b => .ask 2 fun c =>
        if b + c = 9 then .ask 5 fun f => .ask 6 fun g => .leaf (short b c f g)
        else .ask 3 fun d => .ask 4 fun e => .leaf (long b c d e)
    else
      .ask 3 fun d => .ask 4 fun e => .ask 5 fun f => .ask 6 fun g =>
        .leaf (positive a d e f g)

theorem run (x : Row 9) : plan.eval x = test x ∧ (plan.path x).length = 5 := by
  unfold plan test
  by_cases a : x 0 = 0
  · by_cases b : x 1 + x 2 = 9 <;> simp [Tree.eval,Tree.path,a,b]
  · simp [Tree.eval,Tree.path,a]

theorem adaptive : AdaptiveAtMost cap 11 result 5 := by
  exact ⟨plan,fun x h => (run x).1.trans (result_eq h).symm,
    fun x _ => Nat.le_of_eq (run x).2⟩

theorem fixed : Sufficient cap 11 result [0,1,2,3,4,5,6] := by
  intro x y hx hy agree
  rw [result_eq hx,result_eq hy]
  unfold test
  rw [agree 0 (by decide),
      agree 1 (by decide),
      agree 2 (by decide),
      agree 3 (by decide),
      agree 4 (by decide),
      agree 5 (by decide),
      agree 6 (by decide)]

#print axioms result_eq
#print axioms adaptive
#print axioms fixed

end Transfers.Nine
