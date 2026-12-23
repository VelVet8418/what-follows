import EightPlan
import BatchFrame

/-!
# A finite adversary for the two-letter problem

For each first set choose one attainable reply. Every choice of two
positions left hidden after that reply allows a change of decision.
-/
namespace Transfers.Eight

private def row (a b c d e f g h : Nat) : Row 8 :=
  fun k => [a,b,c,d,e,f,g,h][k.val]'k.isLt

def sample : List (Row 8) :=
  [row 0 0 5 6 0 0 2 0,
   row 0 0 5 6 0 2 0 0,
   row 0 0 6 5 0 0 2 0,
   row 0 0 6 5 0 2 0 0,
   row 0 0 6 6 0 0 0 1,
   row 0 0 7 3 3 0 0 0,
   row 0 4 0 6 3 0 0 0,
   row 0 6 0 5 0 0 2 0,
   row 0 6 0 5 0 2 0 0,
   row 0 6 0 6 0 0 0 1,
   row 0 7 0 5 0 0 0 1,
   row 0 7 3 0 3 0 0 0,
   row 3 7 0 0 3 0 0 0,
   row 4 0 0 6 3 0 0 0,
   row 8 0 0 0 3 0 2 0,
   row 8 0 0 0 3 2 0 0,
   row 9 0 0 0 0 2 2 0,
   row 9 0 0 0 2 0 2 0,
   row 9 0 0 0 3 0 0 1]

def altered (x : Row 8) (i j : Cell) : Row 8 :=
  fun k => if k = i then x i - 1 else if k = j then x j + 1 else x k

def change (x : Row 8) (hidden : Block) : Bool :=
  hidden.any fun i => decide (0 < x i) && hidden.any fun j =>
    decide (i ≠ j ∧ x j < base j) && !test 0 0 (altered x i j)

def outside (s : Block) : Block :=
  (List.finRange 8).filter fun i => decide (i ∉ s)

def defeats (first : Block) (pivot : Row 8) : Bool :=
  let fiber := sample.filter fun x => decide (first.map x = first.map pivot)
  (choose 2 (outside first)).all fun h => fiber.any fun x => change x h

def wins (first : Block) : Bool := sample.any (defeats first)

/- Each of the 247 first sets of size at most six has a defeating reply.
The finite calculation is reduced by the Lean kernel. -/
set_option maxHeartbeats 8000000 in
theorem coverage : ∀ k ∈ List.range 7, ∀ s ∈ choose k (List.finRange 8), wins s = true := by
  decide +kernel

#print axioms coverage

end Transfers.Eight
