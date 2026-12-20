import BatchPrefix
import BKeyPlay

/-!
# A prefix with two extra columns for rank three

The adaptive budget is d. If the first d+2 columns E are insufficient,
the following column p completes a sufficient prefix. L is the tail.
-/

namespace Transfers.Triple

variable {m : Nat}

structure Setup (c : Row m) (R d : Nat) (u v : Int)
    (E : List (Fin m)) (p : Fin m) (L : List (Fin m)) : Prop where
  ok : AdaptiveAtMost c R (voteN c 3 3 u v) d
  pos : ∀ i, 0 < c i
  len : E.length = d + 2
  three : 3 ≤ d
  perm : (E ++ p :: L).Perm (List.finRange m)
  tail : L ≠ []
  high : ∀ i ∈ E, c p ≤ c i
  low : ∀ i ∈ L, c i ≤ c p
  sorted : E.Pairwise (fun i j => c j ≤ c i)

def J (R : Nat) (u : Int) : Nat := ((R : Int) - u - 1).toNat
def K (c : Row m) (v : Int) (W : List (Fin m)) : Nat :=
  ((↑(W.map c).sum : Int) - v - 1).toNat
def H (c : Row m) (L : List (Fin m)) (t : Nat) : Nat :=
  (L.map (fun i => min (c i) t)).sum

/-- Both companions lie in E, away from the second-row witness. -/
structure Shape (c : Row m) (u : Int) (E : List (Fin m)) (p : Fin m)
    (A W : List (Fin m)) (α : Row m) (t : Nat) : Prop where
  ad : A.Nodup
  wd : W.Nodup
  la : A.length = 2
  lw : W.length = 3
  ae : A ⊆ E
  we : W ⊆ E
  aw : ∀ i ∈ A, i ∉ W
  pos : 1 ≤ t
  order : ∀ i ∈ A, t ≤ α i
  cap : (↑((A.map α).sum + t) : Int) = u
  fit : ∀ i ∈ A, α i ≤ c i
  room : t + 1 ≤ c p

/-- An allocation with p holding t+1, one donor available in the tail,
    and a successful second-row test on W. -/
structure Layout (c : Row m) (R : Nat) (v : Int) (p : Fin m) (L A W : List (Fin m))
    (α : Row m) (t : Nat) (x : Row m) : Prop where
  hx : Feasible c R x
  xa : ∀ i ∈ A, x i = α i
  xp : x p = t + 1
  small : ∀ k, k ≠ p → k ∉ A → x k ≤ t
  pass : v < (↑(W.map (other c x)).sum : Int)
  donor : ∃ j ∈ L, x j < min (c j) t

structure Normal (c : Row m) (R : Nat) (u v : Int) (E : List (Fin m))
    (p : Fin m) (L A W : List (Fin m)) (α : Row m) (t : Nat)
    : Prop extends Shape c u E p A W α t where
  realize : ∃ x, Layout c R v p L A W α t x

end Transfers.Triple
