import BatchFrame

/-!
# Sums for a normalized boundary transfer
-/

namespace Transfers.Batch

variable {m : Nat} {c x y z w : Row m} {R d A t : Nat} {u v : Int}
variable {E L : List (Fin m)} {p i j a b h : Fin m}

theorem mem_rest (nd : E.Nodup) :
    i ∈ rest E a b h ↔ i ∈ E ∧ i ≠ a ∧ i ≠ b ∧ i ≠ h := by
  simp only [rest, ((nd.erase a).erase b).mem_erase_iff,
    (nd.erase a).mem_erase_iff, nd.mem_erase_iff]
  exact ⟨fun ⟨ih, ib, ia, he⟩ => ⟨he, ia, ib, ih⟩,
    fun ⟨he, ia, ib, ih⟩ => ⟨ih, ib, ia, he⟩⟩

theorem rest_nd (nd : E.Nodup) (a b h : Fin m) :
    (rest E a b h).Nodup := ((nd.erase a).erase b).erase h

theorem rest_perm (nd : E.Nodup) (ha : a ∈ E) (hb : b ∈ E) (hh : h ∈ E)
    (ab : a ≠ b) (ah : a ≠ h) (bh : b ≠ h) :
    (a :: b :: h :: rest E a b h).Perm E := by
  have pb := List.perm_cons_erase (nd.mem_erase_iff.mpr ⟨ab.symm, hb⟩)
  have ph := List.perm_cons_erase ((nd.erase a).mem_erase_iff.mpr
    ⟨bh.symm, nd.mem_erase_iff.mpr ⟨ah.symm, hh⟩⟩)
  exact (((List.perm_cons_erase ha).trans (pb.cons a)).trans ((ph.cons b).cons a)).symm

theorem list_mass (x : Row m) (hi : i ∈ L) :
    (L.map x).sum = x i + ((L.erase i).map x).sum := by
  simpa only [List.map_cons, List.sum_cons] using ((List.perm_cons_erase hi).map x).sum_nat

theorem cell_le_mass (x : Row m) (hi : i ∈ L) : x i ≤ (L.map x).sum := by
  rw [list_mass x hi]
  omega

theorem sum_lt_of_cell (le : ∀ k ∈ L, x k ≤ y k) (hi : i ∈ L) (lt : x i < y i) :
    (L.map x).sum < (L.map y).sum := by
  have rem : ((L.erase i).map x).sum ≤ ((L.erase i).map y).sum :=
    mass_sum_le (fun k hk => le k (List.mem_of_mem_erase hk))
  rw [list_mass x hi, list_mass y hi]
  omega

theorem sum_le_const (le : ∀ k ∈ L, x k ≤ t) : (L.map x).sum ≤ L.length * t := by
  simpa [List.map_const', List.sum_replicate_nat] using
    mass_sum_le (U := L) (x := x) (y := fun _ => t) le

theorem h_donor (lt : (L.map x).sum < H c L t) :
    ∃ j ∈ L, x j < min (c j) t := by
  apply Classical.byContradiction
  intro none
  apply Nat.not_le_of_gt lt
  exact mass_sum_le (fun j hj => Nat.le_of_not_gt fun e => none ⟨j, hj, e⟩)

theorem pair_pass_iff (hx : Feasible c R x)
    (ke : (↑(K c v b h) : Int) + v + 1 = ↑(c b + c h)) :
    v < (↑(other c x b + other c x h) : Int) ↔ x b + x h ≤ K c v b h := by
  have := hx.1 b
  have := hx.1 h
  unfold other
  omega

theorem k_exact (vc : v < (↑(c b + c h) : Int)) :
    (↑(K c v b h) : Int) + v + 1 = ↑(c b + c h) := by
  unfold K
  omega

theorem k_switch (c : Row m) (v : Int) (b h : Fin m) : K c v b h = K c v h b := by
  simp only [K, Nat.add_comm (c b) (c h)]

namespace Shape

variable (n : Shape c u E p a b h A t)
include n

theorem perm (s : Setup c R d u v E p L) : (a :: b :: h :: rest E a b h).Perm E :=
  rest_perm s.nd n.ha n.hb n.hh n.ab n.ah n.bh

theorem len (s : Setup c R d u v E p L) : (rest E a b h).length + 2 = d := by
  have len := (n.perm s).length_eq
  simp only [List.length_cons, s.len] at len
  omega

theorem total_eq (s : Setup c R d u v E p L) (x : Row m) :
    total x = x a + x p + (x b + x h) + ((rest E a b h).map x).sum + (L.map x).sum := by
  rw [s.total_eq, ← ((n.perm s).map x).sum_nat]
  simp only [List.map_cons, List.sum_cons]
  omega

theorem tail_sum (s : Setup c R d u v E p L) (l : Layout c R v p L a b h A t x) :
    (L.map x).sum < H c L t := by
  obtain ⟨j, hj, lt⟩ := l.donor
  apply sum_lt_of_cell (y := fun i => min (c i) t) _ hj lt
  intro k hk
  exact Nat.le_min.mpr ⟨l.hx.1 k, l.small k (s.lp hk) (fun e => s.outside hk (e ▸ n.ha))⟩

end Shape

namespace Normal

variable (n : Normal c R u v E p L a b h A t)
include n

theorem perm (s : Setup c R d u v E p L) : (a :: b :: h :: rest E a b h).Perm E :=
  n.toShape.perm s

theorem len (s : Setup c R d u v E p L) : (rest E a b h).length + 2 = d :=
  n.toShape.len s

theorem g_pos (s : Setup c R d u v E p L) : 1 ≤ (rest E a b h).length := by
  have := n.len s
  have := s.three
  omega

theorem h_pos (s : Setup c R d u v E p L) : 1 ≤ H c L t := by
  obtain ⟨x, l⟩ := n.realize
  have := n.toShape.tail_sum s l
  omega

theorem total_eq (s : Setup c R d u v E p L) (x : Row m) :
    total x = x a + x p + (x b + x h) + ((rest E a b h).map x).sum + (L.map x).sum :=
  n.toShape.total_eq s x

theorem j_eq (s : Setup c R d u v E p L) : R = A + (t + 1) + J R u := by
  obtain ⟨x, l⟩ := n.realize
  have eq := n.total_eq s x
  rw [l.xa, l.xp, l.hx.2] at eq
  have := n.cap
  unfold J
  omega

theorem v_lt : v < (↑(c b + c h) : Int) := by
  obtain ⟨x, l⟩ := n.realize
  have := l.pass
  unfold other at this
  omega

theorem k_eq : (↑(K c v b h) : Int) + v + 1 = ↑(c b + c h) := k_exact n.v_lt

theorem bound (s : Setup c R d u v E p L) :
    J R u + 1 ≤ (rest E a b h).length * t + H c L t + min (K c v b h) (2 * t) := by
  obtain ⟨x, l⟩ := n.realize
  have total := n.total_eq s x
  rw [l.xa, l.xp, l.hx.2] at total
  have ge := sum_le_const (L := rest E a b h) (x := x) (t := t) (by
    intro k hk
    have info := (mem_rest s.nd).mp hk
    exact l.small k (s.ep info.1) info.2.1)
  have := l.small b (s.ep n.hb) n.ab.symm
  have := l.small h (s.ep n.hh) n.ah.symm
  have := (pair_pass_iff l.hx n.k_eq).mp l.pass
  have := n.toShape.tail_sum s l
  have := n.j_eq s
  omega

theorem swap : Normal c R u v E p L a h b A t := by
  obtain ⟨x, l⟩ := n.realize
  exact ⟨⟨n.ha, n.hh, n.hb, n.ah, n.ab, n.bh.symm, n.pos, n.order, n.cap, n.fit, n.room⟩,
    x, l.hx, l.xa, l.xp, l.small, by rw [Nat.add_comm]; exact l.pass, l.donor⟩

end Normal

#print axioms Normal.j_eq
#print axioms Normal.k_eq
#print axioms Normal.bound

end Transfers.Batch
