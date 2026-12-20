import TriUpper

/-!
# Consequences of the depth bound used at an original boundary transfer
-/

namespace Transfers.Triple

variable {m R d t : Nat} {c x y z w α : Row m} {u v : Int}
  {E L A W G M Q : List (Fin m)} {p i j a b h : Fin m}

structure Laws (c : Row m) (R d : Nat) (u v : Int) (E : List (Fin m))
    (p : Fin m) (L : List (Fin m)) : Prop extends Upper c R d u v E p L where
  j_le_k : ∀ {A W α t}, Normal c R u v E p L A W α t → J R u ≤ K c v W
  tail_bound : ∀ {A W α t}, Normal c R u v E p L A W α t → ∀ i ∈ L, c i ≤ t
  common : ∀ {A W α t D Y β r}, Normal c R u v E p L A W α t →
    Normal c R u v E p L D Y β r → Y.Perm W
  gap_p : ∀ {A W α t}, Normal c R u v E p L A W α t → ∀ i ∈ W,
    c p + K c v W < c i + reserve c R d u L t
  gap_l : ∀ {A W α t}, Normal c R u v E p L A W α t → ∀ i ∈ W, ∀ j ∈ L,
    c j + K c v W < c i
  reserve_zero : ∀ {A W α t}, Normal c R u v E p L A W α t → 3 < d →
    reserve c R d u L t = 0

namespace Laws
variable (laws : Laws c R d u v E p L) (n : Normal c R u v E p L A W α t)
include laws n

theorem j_le_t : J R u ≤ t := Nat.le_trans (laws.j_le_k n) (laws.k_le_t n)

theorem tail_sum : H c L t = (L.map c).sum := by
  unfold H
  rw [List.map_congr_left (g := c) (fun i hi => Nat.min_eq_left (laws.tail_bound n i hi))]

theorem reserve_eq (hd : d = 3) : reserve c R d u L t = J R u + 1 - (L.map c).sum := by
  simp only [reserve,hd,Nat.sub_self,Nat.zero_mul,Nat.zero_add,laws.tail_sum n]

end Laws

#print axioms Laws.reserve_eq

end Transfers.Triple
