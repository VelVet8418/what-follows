import TriUnique
import TriTail

/-!
# Tail capacity gaps
-/

namespace Transfers.Triple

variable {m R d t : Nat} {c x y z w α : Row m} {u v : Int}
  {E L A W G M Q : List (Fin m)} {p i j a b h : Fin m}

theorem reserve_zero (s : Setup c R d u v E p L) (n : Normal c R u v E p L A W α t)
    (long : 3 < d) : reserve c R d u L t = 0 := by
  have := Nat.le_trans (j_le_k s (upper s) n) (n.k_le_t s)
  have := s.h_pos n.pos
  have enough : t ≤ (d-3)*t := by
    simpa using Nat.mul_le_mul_right t (show 1 ≤ d-3 by omega)
  unfold reserve
  omega

theorem gap_l (s : Setup c R d u v E p L) (n : Normal c R u v E p L A W α t)
    (i : Fin m) (hi : i ∈ W) (j : Fin m) (hj : j ∈ L) :
    c j + K c v W < c i := by
  have := gap_p s n i hi
  have := Nat.le_trans (j_le_k s (upper s) n) (n.k_le_t s)
  have := n.room
  have le := tail_bound s (upper s) n j hj
  have mass : c j ≤ H c L t := by
    have e := Batch.cell_le_mass (fun i => min (c i) t) hj
    rw [Nat.min_eq_left le] at e
    exact e
  unfold reserve at *
  omega

#print axioms reserve_zero
#print axioms gap_l

end Transfers.Triple
