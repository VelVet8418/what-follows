import BatchFrame

/-!
# Endpoints of the list rule

The ordinary positions M can receive a reassigned companion value.
The marked donor j is handled separately. The choice of a witness
for the second row is left open.
-/

namespace Transfers.Batch

variable {m : Nat}

structure ListEnds (c z : Row m) (R : Nat) (i j a : Fin m) (M : List (Fin m))
    (x y : Row m) (g t : Fin m) : Prop where
  hx : Feasible c R x
  hy : Feasible c R y
  mg : g ∈ M
  gt : g ≠ t
  fixed : a ∉ M → t = a
  moved : a ∈ M → t ∈ M
  xg : x g = z i
  yg : y g = z i + 1
  xt : x t = z a
  yt : y t = z a
  small : ∀ k, k ≠ g → k ≠ t →
    x k ≤ min (z i) (z a) ∧ y k ≤ min (z i) (z a)
  off : ∀ k, k ∉ j :: M → x k = z k ∧ y k = z k
  donor : x j ≤ z j ∧ y j ≤ z j
  step : ∃ f ∈ j :: M, Transfer f g x y

end Transfers.Batch
