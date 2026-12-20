import Adaptive

/-!
# Two largest coordinates

The first and second rows may pass using different pairs. The caps are
integers and the cells are natural numbers.
-/

namespace Transfers

variable {m : Nat}

def other (c x : Row m) : Row m := fun i => c i - x i

def Above (x : Row m) (u : Int) : Prop :=
  ∃ i j, i ≠ j ∧ u < (↑(x i + x j) : Int)

def Pass (c : Row m) (u v : Int) (x : Row m) : Prop :=
  Above x u ∧ Above (other c x) v

def vote (c : Row m) (u v : Int) (x : Row m) : Bool :=
  @decide (Pass c u v x) (by unfold Pass Above; infer_instance)

@[simp] theorem vote_true {c x : Row m} {u v : Int} :
    vote c u v x = true ↔ Pass c u v x := by
  simp [vote]

/-- The set E contains the large columns. Its order within ties is immaterial. -/
structure Large (c : Row m) (E : List (Fin m)) (d : Nat) : Prop where
  nd : E.Nodup
  len : E.length = d + 2
  two : 2 ≤ d
  dom : ∀ k ∈ E, ∀ t, t ∉ E → c t ≤ c k

/-- The failing row z can cross its cap by moving one unit from j to i.
    The companion of i is a. -/
structure Jump (c : Row m) (R : Nat) (u : Int) (E : List (Fin m))
    (z : Row m) (i j a : Fin m) : Prop where
  hz : Feasible c R z
  mi : i ∉ E
  mj : j ∉ E
  ij : i ≠ j
  ai : a ≠ i
  aj : a ≠ j
  pos : 0 < z j
  room : z i + 1 ≤ c i
  cap : (↑(z i + z a) : Int) = u
  small : ∀ k, k ≠ i → k ≠ a → z k ≤ min (z i) (z a)

/-- The second row crosses its cap on j and h. -/
structure Both (c z : Row m) (v : Int) (i j h : Fin m) : Prop where
  order : c i ≤ c j
  hi : h ≠ i
  hj : h ≠ j
  pass : v < (↑(other c z j + 1 + other c z h) : Int)

/-- The second row already passes on p and q, without i. -/
structure Other (c z : Row m) (v : Int) (i p q : Fin m) : Prop where
  pi : p ≠ i
  qi : q ≠ i
  pq : p ≠ q
  pass : v < (↑(other c z p + other c z q) : Int)

end Transfers
