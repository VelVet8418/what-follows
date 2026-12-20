import TriDeltaCount

/-!
# Tail allocations for the excess-mass argument

Use as much of the excess as possible in the tail. If ordinary entries
remain, their total then leaves at least one unit of spare capacity at
one entry, q. The alternate allocation lowers the tail total by one.
-/

namespace Transfers.Triple.Delta

variable {m R t d k q : Nat} {c z w x y r α β γ : Row m} {u v : Int}
  {A E Y B C G D L M U W Q X P : List (Fin m)} {i j g f p a h : Fin m}
  {S T : List Nat}
variable {mode : Mode}

structure Plan (c : Row m) (R d : Nat) (u v : Int) (W L : List (Fin m)) (α : Row m)
    (t q : Nat) (S : List Nat) (r w : Row m) : Prop where
  num : S.length + 1 + (if d = 3 then 0 else 1) + 2 = d
  small : ∀ b ∈ S, b ≤ t
  last : q < t
  total : S.sum + q + K c v W + (L.map r).sum = J R u
  positive : 0 < (L.map r).sum
  less : (L.map w).sum + 1 = (L.map r).sum
  le : (L.map r).sum ≤ H c L t
  room : d = 3 → q = 0 ∧ (L.map r).sum < H c L t
  fit : ∀ k ∈ L, r k ≤ min (c k) t ∧ w k ≤ min (c k) t
  keep : ∀ k, k ∉ L → r k = α k ∧ w k = α k

private theorem ordinary_split (s : Setup c R d u v E p L) (n : Normal c R u v E p L A W α t)
    (lt : k + 1 ≤ (d - 3) * t + H c L t) :
    ∃ q, ∃ S : List Nat, S.length + 1 + (if d = 3 then 0 else 1) + 2 = d ∧
      (∀ b ∈ S, b ≤ t) ∧ q < t ∧ S.sum + q = k - min k (H c L t) ∧
      (d = 3 → q = 0 ∧ k < H c L t) := by
  have pos := n.pos
  by_cases solo : d = 3
  · rw [solo] at lt
    simp at lt
    exact ⟨0, [], by simp [solo], by simp, pos, by simp; omega, fun _ => ⟨rfl, lt⟩⟩
  let G := ordinary E A W
  have count : G.length + 3 = d := n.len s
  have gt : 0 < G.length := by omega
  have positive := Nat.mul_pos gt pos
  rw [show d - 3 = G.length by omega] at lt
  let a := k - min k (H c L t)
  have below : a < G.length * t := by unfold a; omega
  have nd : G.Nodup := rest_nd s.nd _
  obtain ⟨x, mass, fit, _⟩ := Batch.allocate_flat nd (Nat.le_of_lt below)
  obtain ⟨i, hi, low⟩ : ∃ i ∈ G, x i < t := by
    apply Classical.byContradiction
    intro none
    have full : (G.map x).sum = G.length * t :=
      sum_const x (fun i hi => Nat.le_antisymm (fit i hi)
        (Nat.le_of_not_gt fun h => none ⟨i, hi, h⟩))
    omega
  refine ⟨x i, (G.erase i).map x, ?_, ?_, low, ?_, fun e => False.elim (solo e)⟩
  · rw [List.length_map, List.length_erase_of_mem hi, ite_eq_right solo]
    omega
  · intro b hb
    obtain ⟨i, hit, rfl⟩ := List.mem_map.mp hb
    exact fit i (List.mem_of_mem_erase hit)
  · rw [Batch.list_mass _ hi] at mass
    rw [Nat.add_comm]
    exact mass

theorem prepare (s : Setup c R d u v E p L) (n : Normal c R u v E p L A W α t)
    (deficit : K c v W < J R u) :
    ∃ q S r w, Plan c R d u v W L α t q S r w := by
  let k := J R u - K c v W
  have bound := n.bound s
  obtain ⟨q, S, num, small, last, total, room⟩ :=
    ordinary_split (k := k) s n (by unfold k; omega)
  let h := min k (H c L t)
  have le : h ≤ H c L t := Nat.min_le_right ..
  have pos : 0 < h := by
    have := s.h_pos n.pos
    unfold h k
    omega
  have make (b : Nat) (limit : b ≤ H c L t) :=
    allocate_bounded s.ld α (fun _ => 0) (fun i => min (c i) t) b
      (fun _ _ => Nat.zero_le _) (by simp [List.map_const', List.sum_replicate_nat]) limit
  obtain ⟨r, mass, fit, old⟩ := make h le
  obtain ⟨w, less, fit', old'⟩ := make (h - 1) (by omega)
  refine ⟨q, S, r, w, num, small, last, ?_, by omega, by omega, by omega, ?_,
    fun i hi => ⟨(fit i hi).2, (fit' i hi).2⟩, fun i hi => ⟨old i hi, old' i hi⟩⟩
  · rw [total, mass]
    unfold h k
    omega
  · intro eq
    have := room eq
    rw [mass]
    unfold h
    omega

namespace Plan

variable (plan : Plan c R d u v W L α t q S r w)
include plan

theorem count (s : Setup c R d u v E p L) (n : Shape c u E p A W α t)
    (roles : Roles A α t B C) (ok : mode.valid (d = 3) True (pool p B (ordinary E A W)).length) :
    (pool p B (ordinary E A W)).length = (B.map α ++ S ++ mode.last t q).length := by
  have := roles.count s n
  have := roles.lengths n.la
  have := plan.num
  cases mode <;> simp only [Mode.valid, Mode.last, List.length_append, List.length_map,
    List.length_cons, List.length_nil] at ok ⊢ <;> split at * <;> omega

theorem values {fresh : Prop} (ok : mode.valid (d = 3) fresh k) :
    S.sum + (mode.last t q).sum + K c v W + (L.map (mode.base r w)).sum = t + 1 + J R u := by
  have := plan.total
  have := plan.less
  cases mode <;> simp only [Mode.last, List.sum_cons, List.sum_nil, Mode.base]
  · have := plan.room ok
    omega
  · omega
  · omega
  · omega

theorem outside (mode : Mode) (i) (hi : i ∉ L) : mode.base r w i = α i := by
  have := plan.keep i hi
  cases mode <;> simp only [Mode.base, this.1, this.2]

theorem fits (mode : Mode) (i) (hi : i ∈ L) : mode.base r w i ≤ min (c i) t := by
  have := plan.fit i hi
  cases mode <;> simp only [Mode.base] <;> omega

end Plan

#print axioms prepare

end Transfers.Triple.Delta
