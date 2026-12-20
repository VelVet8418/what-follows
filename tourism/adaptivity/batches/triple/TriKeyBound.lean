import TriShort
import TriSplitFinish

/-!
# The witness cannot absorb t+1

When both excesses are large the split argument is available.
When only the capacity excess is large, enlarge the ordinary list.
-/

namespace Transfers.Triple

variable {m R d t : Nat} {c x y z w α : Row m} {u v : Int}
  {E L A W G M Q : List (Fin m)} {p i j h : Fin m}
variable {B C U D V X Y : List (Fin m)} {g f : Fin m}
variable {P F : List (Fin m)} {a b : Nat} {r : Row m}

namespace Normal
variable (n : Normal c R u v E p L A W α t) (s : Setup c R d u v E p L)
include n s

private theorem split_exists (hj : t < J R u) (hk : t < K c v W) :
    ∃ a b z, Layout c R v p L A W α t z ∧ Split c v W t a b ∧
      (W.map z).sum = a + t + b := by
  let h := min (J R u) (min (K c v W) (3 * t))
  let a := h - 2 * t
  let b := h - a - t
  have := n.pos
  have bounds : a ≤ t ∧ 1 ≤ b ∧ b ≤ t ∧ a + t + b = h := by
    unfold b a h
    omega
  obtain ⟨r,rm,limit,_⟩ := Batch.allocate_flat n.wd
    (show h ≤ W.length * t by rw [n.lw]; unfold h; omega)
  have := n.bound s
  have := s.h_pos n.pos
  obtain ⟨z,l,zw⟩ := n.layout s (n.j_eq s) n.v_lt limit
    (by rw [rm]; unfold h; omega) (by rw [rm]; unfold h; omega)
    (by rw [rm]; unfold h; omega)
  have := n.k_eq
  exact ⟨a,b,z,l,⟨n.wd,n.lw,fun i hi => Nat.le_trans n.room (s.high i (n.we hi)),
    bounds.1,bounds.2.2.1,bounds.2.1,by rw [bounds.2.2.2]; unfold h; omega⟩,
    by rw [List.map_congr_left zw,rm,bounds.2.2.2]⟩

theorem min_le_t : min (J R u) (K c v W) ≤ t := by
  apply Nat.le_of_not_gt
  intro large
  obtain ⟨β,B,C,n',r,_⟩ := n.balance s
  obtain ⟨a,b,z,l,split,mass⟩ := n'.split_exists s (by omega) (by omega)
  by_cases size : ordinary E A W ≠ [] ∨ B = []
  · exact n'.split_with_list s r l split mass size
  have empty : ordinary E A W = [] := Decidable.byContradiction fun ne => size (.inl ne)
  have len := n.len s
  rw [empty,List.length_nil] at len
  exact n'.split_short s r l split mass len.symm (fun e => size (.inr e))

theorem k_le_t : K c v W ≤ t := by
  apply Nat.le_of_not_gt
  intro large
  have := n.min_le_t s
  obtain ⟨β,B,C,n',r,_⟩ := n.balance s
  exact n'.enlarge s r (by omega) large

end Normal

#print axioms Normal.min_le_t
#print axioms Normal.k_le_t

end Transfers.Triple
