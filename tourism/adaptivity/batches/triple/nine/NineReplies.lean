import NinePlan
import BatchFrame

/-!
# A finite adversary for the two-letter problem

For each first set choose one attainable reply. Every choice of three
positions left hidden after that reply allows a change of decision.
-/
namespace Transfers.Nine

private def row (a b c d e f g h i : Nat) : Row 9 :=
  fun k => [a,b,c,d,e,f,g,h,i][k.val]'k.isLt

def sample : List (Row 9) :=
  [row 0 0 5 3 3 0 0 0 0,
   row 0 4 5 0 0 0 2 0 0,
   row 0 4 5 0 0 2 0 0 0,
   row 0 5 0 3 3 0 0 0 0,
   row 0 5 4 0 0 0 2 0 0,
   row 0 5 4 0 0 2 0 0 0,
   row 0 5 5 0 0 0 0 0 1,
   row 0 5 5 0 0 0 0 1 0,
   row 0 5 5 0 0 0 1 0 0,
   row 0 5 5 0 0 1 0 0 0,
   row 5 0 0 3 3 0 0 0 0,
   row 6 0 0 0 3 0 2 0 0,
   row 6 0 0 0 3 2 0 0 0,
   row 6 0 0 2 3 0 0 0 0,
   row 6 0 0 3 0 0 2 0 0,
   row 6 0 0 3 0 2 0 0 0,
   row 6 0 0 3 2 0 0 0 0]

def altered (x : Row 9) (i j : Cell) : Row 9 :=
  fun k => if k = i then x i - 1 else if k = j then x j + 1 else x k

def change (x : Row 9) (hidden : Block) : Bool :=
  hidden.any fun i => decide (0 < x i) && hidden.any fun j =>
    decide (i ≠ j ∧ x j < cap j) && !test (altered x i j)

def outside (s : Block) : Block :=
  (List.finRange 9).filter fun i => decide (i ∉ s)

def defeats (first : Block) (pivot : Row 9) : Bool :=
  let fiber := sample.filter fun x => decide (first.map x = first.map pivot)
  (choose 3 (outside first)).all fun h => fiber.any fun x => change x h

def wins (first : Block) : Bool := sample.any (defeats first)

private theorem checked :
    ∀ x ∈ sample, (∀ i ∈ List.finRange 9, x i ≤ cap i) ∧ total x = 11 ∧ test x = true := by
  decide +kernel

theorem accepted {x : Row 9} (h : x ∈ sample) : OK x ∧ result x = true := by
  obtain ⟨b,t,yes⟩ := checked x h
  have ok : OK x := ⟨fun i => b i (List.mem_finRange i),t⟩
  exact ⟨ok,(result_eq ok).trans yes⟩

/- Each of the 466 first sets of size at most six has a defeating reply.
The finite calculation is reduced by the Lean kernel. -/
set_option maxHeartbeats 8000000 in
theorem coverage : ∀ k ∈ List.range 7, ∀ s ∈ choose k (List.finRange 9), wins s = true := by
  decide +kernel

#print axioms accepted
#print axioms coverage

end Transfers.Nine
