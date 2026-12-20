import RankBound
import PairTools
import Ordered
import MassTools

/-!
# A sorted prefix with one further boundary column

The budget is d. The first d+1 columns form E, the next one is p and
the nonempty remainder is L. The caps u and v are strict, as in Peaks.
-/

namespace Transfers.Batch

variable {m : Nat}

structure Setup (c : Row m) (R d : Nat) (u v : Int)
    (E : List (Fin m)) (p : Fin m) (L : List (Fin m)) : Prop where
  ok : AdaptiveAtMost c R (vote c u v) d
  pos : ∀ i, 0 < c i
  len : E.length = d + 1
  three : 3 ≤ d
  perm : (E ++ p :: L).Perm (List.finRange m)
  tail : L ≠ []
  high : ∀ i ∈ E, c p ≤ c i
  low : ∀ i ∈ L, c i ≤ c p

/-- In the first row, j gives one unit to i. -/
def Boundary (p : Fin m) (L : List (Fin m)) (i j : Fin m) : Prop :=
  (i = p ∧ j ∈ L) ∨ (j = p ∧ i ∈ L)

def SamePair (b h b' h' : Fin m) : Prop :=
  (b' = b ∧ h' = h) ∨ (b' = h ∧ h' = b)

def rest (E : List (Fin m)) (a b h : Fin m) : List (Fin m) :=
  ((E.erase a).erase b).erase h

def J (R : Nat) (u : Int) : Nat := ((R : Int) - u - 1).toNat
def K (c : Row m) (v : Int) (b h : Fin m) : Nat :=
  ((↑(c b + c h) : Int) - v - 1).toNat
def H (c : Row m) (L : List (Fin m)) (t : Nat) : Nat :=
  (L.map (fun i => min (c i) t)).sum

structure Shape (c : Row m) (u : Int) (E : List (Fin m)) (p a b h : Fin m)
    (A t : Nat) : Prop where
  ha : a ∈ E
  hb : b ∈ E
  hh : h ∈ E
  ab : a ≠ b
  ah : a ≠ h
  bh : b ≠ h
  pos : 1 ≤ t
  order : t ≤ A
  cap : (↑(A + t) : Int) = u
  fit : A ≤ c a
  room : t + 1 ≤ c p

structure Layout (c : Row m) (R : Nat) (v : Int) (p : Fin m) (L : List (Fin m))
    (a b h : Fin m) (A t : Nat) (x : Row m) : Prop where
  hx : Feasible c R x
  xa : x a = A
  xp : x p = t + 1
  small : ∀ k, k ≠ p → k ≠ a → x k ≤ t
  pass : v < (↑(other c x b + other c x h) : Int)
  donor : ∃ j ∈ L, x j < min (c j) t

structure Normal (c : Row m) (R : Nat) (u v : Int) (E : List (Fin m))
    (p : Fin m) (L : List (Fin m)) (a b h : Fin m) (A t : Nat)
    : Prop extends Shape c u E p a b h A t where
  realize : ∃ x, Layout c R v p L a b h A t x

end Transfers.Batch
