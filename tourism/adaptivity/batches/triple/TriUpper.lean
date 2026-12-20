import TriRoles

/-!
# The least mass required on the witness

Only the large companion positions must stay fixed. A different triple
that reaches the capacity threshold would contradict the depth bound.
-/

namespace Transfers.Triple

variable {m R d t : Nat} {c x y z w α : Row m} {u v : Int}
  {E L A W G M Q : List (Fin m)} {p i j a b h : Fin m}

variable {Y : List (Fin m)}

def reserve (c : Row m) (R d : Nat) (u : Int) (L : List (Fin m)) (t : Nat) :=
  J R u + 1 - ((d - 3) * t + H c L t)

structure Upper (c : Row m) (R d : Nat) (u v : Int) (E : List (Fin m))
    (p : Fin m) (L : List (Fin m)) : Prop where
  k_le_t : ∀ {A W α t}, Normal c R u v E p L A W α t → K c v W ≤ t
  unique : ∀ {A W α t Y}, Normal c R u v E p L A W α t →
    Y.Nodup → Y.length = 3 → Y ⊆ E → (∀ i ∈ A, t + 1 < α i → i ∉ Y) →
    v + (↑(reserve c R d u L t) : Int) < ↑(Y.map c).sum → Y.Perm W

namespace Normal

variable (n : Normal c R u v E p L A W α t) (s : Setup c R d u v E p L)
include n s

theorem reserve_le : reserve c R d u L t ≤ K c v W := by
  have := n.bound s
  unfold reserve
  omega

theorem eligible : v + (↑(reserve c R d u L t) : Int) < ↑(W.map c).sum := by
  have := n.k_eq
  have := n.reserve_le s
  omega

theorem reserve_total : reserve c R d u L t ≤ J R u := by
  have := s.h_pos n.pos
  unfold reserve
  omega

end Normal

theorem Upper.gap (up : Upper c R d u v E p L)
    (n : Normal c R u v E p L A W α t) (hw : i ∈ W) (hy : j ∈ E) (jw : j ∉ W)
    (small : j ∈ A → α j ≤ t + 1) :
    c j + K c v W < c i + reserve c R d u L t := by
  have gap : (↑((j :: W.erase i).map c).sum : Int) ≤
      v + (↑(reserve c R d u L t) : Int) := by
    apply Int.le_of_not_gt
    intro cap
    have perm := up.unique n (List.nodup_cons.mpr
      ⟨fun h => jw (List.mem_of_mem_erase h), n.wd.erase i⟩)
      (by rw [List.length_cons, List.length_erase_of_mem hw, n.lw])
      (by intro k hk
          rcases List.mem_cons.mp hk with rfl | h
          · exact hy
          · exact n.we (List.mem_of_mem_erase h))
      (by intro k hk big mem
          rcases List.mem_cons.mp mem with rfl | h
          · exact Nat.not_lt_of_ge (small hk) big
          · exact n.aw k hk (List.mem_of_mem_erase h)) cap
    exact jw (perm.mem_iff.mp List.mem_cons_self)
  have := swap_sum hw j c
  have := n.k_eq
  omega

#print axioms Upper.gap

end Transfers.Triple
