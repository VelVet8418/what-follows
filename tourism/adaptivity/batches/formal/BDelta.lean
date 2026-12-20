import BDeltaBound
import BJump
import BKey

/-!
# The first row's residual mass fits inside the witness allowance

This combines boundary normalization, the upper bound on K and the
two uniqueness results with the timed reply strategy.
-/

namespace Transfers.Batch

variable {m : Nat} {c : Row m} {R d A t : Nat} {u v : Int}
  {p a b h : Fin m} {E L : List (Fin m)}

theorem j_le_k (s : Setup c R d u v E p L) (n : Normal c R u v E p L a b h A t) :
    J R u ≤ K c v b h :=
  Delta.j_le_k_of s n (k_le_t s n)
    (fun bd jump hw tr pass => normalize s bd jump hw tr pass)
    (fun n' => fixed_unique s n n')
    (fun n' => mobile_unique s n n')

#print axioms j_le_k

end Transfers.Batch
