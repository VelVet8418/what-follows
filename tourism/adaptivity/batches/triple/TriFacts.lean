import TriLists

/-!
# Bounds on the mass outside the companion pair
-/

namespace Transfers.Triple

variable {m R d t : Nat} {c x y z w α : Row m} {u v : Int}
  {E L A W G M Q : List (Fin m)} {p i j a b h : Fin m}

def ordinary (E A W : List (Fin m)) := rest E (A ++ W)

@[simp] theorem mem_ordinary : i ∈ ordinary E A W ↔ i ∈ E ∧ i ∉ A ∧ i ∉ W := by
  simp [ordinary, not_or]

namespace Shape

variable (n : Shape c u E p A W α t)
include n

theorem wa (hi : i ∈ W) : i ∉ A := fun h => n.aw i h hi
theorem ap (s : Setup c R d u v E p L) (hi : i ∈ A) : i ≠ p := s.ep (n.ae hi)
theorem wp (s : Setup c R d u v E p L) (hi : i ∈ W) : i ≠ p := s.ep (n.we hi)
theorem pa (s : Setup c R d u v E p L) : p ∉ A := fun h => s.mp (n.ae h)
theorem pw (s : Setup c R d u v E p L) : p ∉ W := fun h => s.mp (n.we h)

theorem perm (s : Setup c R d u v E p L) : (A ++ W ++ ordinary E A W).Perm E := by
  apply detached s.nd (append_nd n.ad n.wd n.aw)
  intro i hi
  exact (List.mem_append.mp hi).elim (fun h => n.ae h) (fun h => n.we h)

theorem len (s : Setup c R d u v E p L) : (ordinary E A W).length + 3 = d := by
  have := (n.perm s).length_eq
  rw [List.length_append, List.length_append, n.la, n.lw, s.len] at this
  omega

theorem total_eq (s : Setup c R d u v E p L) (x : Row m) :
    total x = (A.map x).sum + x p + (W.map x).sum +
      ((ordinary E A W).map x).sum + (L.map x).sum := by
  rw [s.total_eq, ← ((n.perm s).map x).sum_nat]
  simp only [List.map_append, List.sum_append]
  omega

theorem tail_sum (s : Setup c R d u v E p L) (l : Layout c R v p L A W α t x) :
    (L.map x).sum < H c L t := by
  obtain ⟨j, hj, lt⟩ := l.donor
  apply Batch.sum_lt_of_cell (y := fun i => min (c i) t) _ hj lt
  intro k hk
  exact Nat.le_min.mpr ⟨l.hx.1 k, l.small k (s.lp hk)
    (fun h => s.outside hk (n.ae h))⟩

end Shape

namespace Normal

variable (n : Normal c R u v E p L A W α t)
include n

theorem j_eq (s : Setup c R d u v E p L) : R = (A.map α).sum + (t + 1) + J R u := by
  obtain ⟨x, l⟩ := n.realize
  have eq := n.total_eq s x
  rw [List.map_congr_left l.xa, l.xp, l.hx.2] at eq
  have := n.cap
  unfold J
  omega

theorem v_lt : v < (↑(W.map c).sum : Int) := by
  obtain ⟨x, l⟩ := n.realize
  have := l.pass
  have := sum_other l.hx W
  omega

theorem k_eq : (↑(K c v W) : Int) + v + 1 = ↑(W.map c).sum := k_exact n.v_lt

theorem bound (s : Setup c R d u v E p L) :
    J R u + 1 ≤ (d - 3) * t + H c L t + min (K c v W) (3 * t) := by
  obtain ⟨x, l⟩ := n.realize
  have total := n.total_eq s x
  rw [List.map_congr_left l.xa, l.xp, l.hx.2] at total
  have ge := Batch.sum_le_const (L := ordinary E A W) (x := x) (t := t) (by
    intro k hk
    obtain ⟨he,ha,_⟩ := mem_ordinary.mp hk
    exact l.small k (s.ep he) ha)
  have := n.len s
  rw [show (ordinary E A W).length = d - 3 by omega] at ge
  have we := Batch.sum_le_const (L := W) (x := x) (t := t)
    (fun _ hi => l.small _ (n.wp s hi) (n.wa hi))
  rw [n.lw] at we
  have := witness_mass l.hx l.pass
  have := n.tail_sum s l
  have := n.j_eq s
  omega

end Normal

#print axioms Normal.j_eq
#print axioms Normal.k_eq
#print axioms Normal.bound

end Transfers.Triple
