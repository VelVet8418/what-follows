import MassTools
import Parts
import WitnessN
import PairTools

/-!
# Redistributing mass on an exclusive part

The columns U belong to the first witness and lie outside the second.
Redistributing the second row on U preserves the first witness sum.
A lower bound on each remaining first entry keeps that witness optimal.
Its attained minimum can increase, so we recompute the minimum.
-/

namespace Transfers

variable {m : Nat} {c z y : Row m} {R h k d s t : Nat} {u v : Int}
  {i j : Fin m} {E A H G U W : List (Fin m)}

/-- Redistributing the second row on U leaves the first witness at its cap
as long as every new entry of the first row on U is at least s. -/
private theorem place_first (st : Stage c z R h k d u v E i j A s)
    (parts : Parts E A H G U W) (sum : (U.map y).sum = (U.map (other c z)).sum)
    (limit : ∀ a ∈ U, y a ≤ c a - s) (off : ∀ a, a ∉ U → y a = other c z a) :
    ∃ z' s', Stage c z' R h k d u v E i j A s' ∧
      (∀ a, a ∉ U → z' a = z a) ∧ other c z' = y := by
  let z' := other c y
  have bounded : ∀ a, z' a ≤ c a := fun _ => Nat.sub_le _ _
  have inv : other c z' = y := by
    funext a
    have le : y a ≤ c a := by
      by_cases ha : a ∈ U
      · exact Nat.le_trans (limit a ha) (Nat.sub_le _ _)
      · rw [off a ha]
        exact Nat.sub_le _ _
    change c a - (c a - y a) = y a
    omega
  have same : ∀ a, a ∉ U → z' a = z a := by
    intro a ha
    change c a - y a = z a
    rw [off a ha]
    exact congrFun (other_other st.hz) a
  have eq : (U.map z').sum = (U.map z).sum := by
    have lhs := mass_other_sum (U := U) (x := z') (c := c) (fun a _ => bounded a)
    have rhs := mass_other_sum (U := U) (x := z) (c := c) (fun a _ => st.hz.1 a)
    rw [inv, sum] at lhs
    omega
  have hz' : Feasible c R z' :=
    ⟨bounded, (total_eq_of_partial_sum parts.nu same eq).trans st.hz.2⟩
  have sub : U ⊆ A := fun {a} ha => ((parts.u a).mp ha).2.1
  have sumA := sum_on_superset parts.nu st.jump.nd sub same eq
  have fixed : ∀ a, a ∉ A → z' a = z a := fun a ha => same a (fun e => ha (sub e))
  have zi := fixed i st.jump.mi
  have high : ∀ a ∈ A, s ≤ z' a := by
    intro a ha
    by_cases hu : a ∈ U
    · have := limit a hu
      have := st.jump.high a ha
      have := st.hz.1 a
      change s ≤ c a - y a
      omega
    · rw [same a hu]
      exact st.jump.high a ha
  have nz : (i :: A).map z' ≠ [] := by simp
  let s' := ((i :: A).map z').min nz
  obtain ⟨att, smallest⟩ := List.min?_eq_some_iff.mp (List.min?_eq_some_min nz)
  have grows : s ≤ s' := by
    obtain ⟨a, ha, e⟩ := List.mem_map.mp att
    unfold s'
    rw [← e]
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [zi]
      exact st.jump.low
    · exact high a ha
  refine ⟨z', s', ⟨st.ok, hz', st.frame, ?_⟩, same, inv⟩
  refine ⟨st.jump.nd, st.jump.len, st.jump.mi, st.jump.mj, ?_, ?_, ?_, att, ?_, ?_, ?_⟩
  · rw [fixed j st.jump.mj]
    exact st.jump.pos
  · rw [zi]
    exact st.jump.room
  · rw [zi, sumA]
    exact st.jump.cap
  · exact smallest _ (List.mem_map_of_mem List.mem_cons_self)
  · intro a ha
    exact smallest _ (List.mem_map_of_mem (List.mem_cons_of_mem i ha))
  · intro a ai ha
    rw [fixed a ha]
    exact Nat.le_trans (st.jump.small a ai ha) grows

/-- If the second entries on U are also at most t, both witnesses stay
at their caps and the second threshold is still attained. -/
private theorem place_both (st : Stage c z R h k d u v E i j A s)
    (cy : Cross c (other c z) k v j i H t) (parts : Parts E A H G U W)
    (sum : (U.map y).sum = (U.map (other c z)).sum)
    (limit : ∀ a ∈ U, y a ≤ min t (c a - s)) (off : ∀ a, a ∉ U → y a = other c z a) :
    ∃ z' s', Stage c z' R h k d u v E i j A s' ∧ Cross c (other c z') k v j i H t ∧
      (∀ a, a ∉ U → z' a = z a) ∧ other c z' = y := by
  obtain ⟨z', s', st', same, inv⟩ := place_first st parts sum
    (fun a ha => Nat.le_trans (limit a ha) (Nat.min_le_right _ _)) off
  have yi := off i (fun e => st.frame.mi ((parts.u i).mp e).1)
  have yj := off j (fun e => st.frame.mj ((parts.u j).mp e).1)
  have kept : ∀ a ∈ H, y a = other c z a :=
    fun a ha => off a (fun e => ((parts.u a).mp e).2.2 ha)
  refine ⟨z', s', st', ?_, same, inv⟩
  rw [inv]
  refine ⟨cy.nd, cy.len, cy.mi, cy.mj, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [yi]
    exact cy.pos
  · rw [yj]
    exact cy.room
  · rw [yj, List.map_congr_left kept]
    exact cy.cap
  · rw [List.map_cons, yj, List.map_congr_left kept]
    exact cy.att
  · rw [yj]
    exact cy.low
  · intro a ha
    rw [kept a ha]
    exact cy.high a ha
  · intro a aj ah
    by_cases hu : a ∈ U
    · exact Nat.le_trans (limit a hu) (Nat.min_le_left _ _)
    · rw [off a hu]
      exact cy.small a aj ah

private theorem unit_fits (st : Stage c z R h k d u v E i j A s)
    (cy : Cross c (other c z) k v j i H t) (parts : Parts E A H G U W) :
    ∀ a ∈ U, 1 ≤ min t (c a - s) := by
  intro a ha
  have := cy.pos
  have := cy.small i st.frame.ij cy.mj
  have := (st.frame.dom a ((parts.u a).mp ha).1).1
  have := st.jump.room
  have := st.jump.low
  omega

private theorem binary_fill (nd : U.Nodup) (z : Row m) (n : Nat) (size : n ≤ U.length) :
    ∃ y : Row m, (U.map y).sum = n ∧ (∀ a ∈ U, y a ≤ 1) ∧
      ∀ a, a ∉ U → y a = z a := by
  obtain ⟨y, sum, bound, off⟩ := allocate_bounded nd z (fun _ => 0) (fun _ => 1) n
    (fun _ _ => Nat.zero_le _) (by simp [List.map_const', List.sum_replicate_nat])
    (by simpa [List.map_const', List.sum_replicate_nat] using size)
  exact ⟨y, sum, fun a ha => (bound a ha).2, off⟩

private theorem positive_length (le : ∀ a ∈ U, y a ≤ 1) :
    (U.filter (fun a => decide (0 < y a))).length = (U.map y).sum := by
  induction U with
  | nil => rfl
  | cons a U ih =>
    have := le a List.mem_cons_self
    have rest := ih (fun b hb => le b (List.mem_cons_of_mem a hb))
    by_cases pos : 0 < y a <;> simp [pos, rest] <;> omega

/-- Mark n positions with a unit, then fill the remaining mass without
losing any of these units. Fewer than n questions miss a marked position. -/
theorem rich_mass (st : Stage c z R h k d u v E i j A s)
    (cy : Cross c (other c z) k v j i H t) (parts : Parts E A H G U W)
    (n : Nat) (size : n ≤ U.length) (mass : n ≤ (U.map (other c z)).sum) :
    ∃ z' s', Stage c z' R h k d u v E i j A s' ∧ Cross c (other c z') k v j i H t ∧
      (∀ a, a ∉ U → z' a = z a) ∧ ∀ Q : List (Fin m), Q.length < n →
        ∃ a ∈ U, a ∉ Q ∧ 0 < other c z' a := by
  obtain ⟨lo, nlo, binary, _⟩ := binary_fill parts.nu (other c z) n size
  let hi : Row m := fun a => min t (c a - s)
  have ok : ∀ a ∈ U, lo a ≤ hi a :=
    fun a ha => Nat.le_trans (binary a ha) (unit_fits st cy parts a ha)
  have orig : ∀ a ∈ U, other c z a ≤ hi a := by
    intro a ha
    obtain ⟨ae, aa, ah⟩ := (parts.u a).mp ha
    have aj : a ≠ j := fun e => st.frame.mj (e ▸ ae)
    have := st.jump.high a aa
    exact Nat.le_min.mpr ⟨cy.small a aj ah, by unfold other; omega⟩
  obtain ⟨y, sum, bound, off⟩ := allocate_bounded parts.nu (other c z) lo hi _
    ok (nlo ▸ mass) (mass_sum_le orig)
  obtain ⟨z', s', st', cy', same, inv⟩ :=
    place_both st cy parts sum (fun a ha => (bound a ha).2) off
  refine ⟨z', s', st', cy', same, ?_⟩
  intro Q short
  have nd : (U.filter (fun a => decide (0 < lo a))).Nodup :=
    List.filter_sublist.nodup parts.nu
  obtain ⟨a, ha, aq⟩ := untouched (Q := Q) nd (by rw [positive_length binary, nlo]; exact short)
  obtain ⟨au, pos⟩ := List.mem_filter.mp ha
  refine ⟨a, au, aq, ?_⟩
  rw [inv]
  exact Nat.lt_of_lt_of_le (of_decide_eq_true pos) (bound a au).1

/-- If the mass is at most the number of positions, spread it into
zeros and ones. -/
theorem sparse_mass (st : Stage c z R h k d u v E i j A s)
    (cy : Cross c (other c z) k v j i H t) (parts : Parts E A H G U W)
    (mass : (U.map (other c z)).sum ≤ U.length) :
    ∃ z' s', Stage c z' R h k d u v E i j A s' ∧ Cross c (other c z') k v j i H t ∧
      (∀ a, a ∉ U → z' a = z a) ∧ ∀ a ∈ U, other c z' a ≤ 1 := by
  obtain ⟨y, sum, binary, off⟩ := binary_fill parts.nu (other c z) _ mass
  obtain ⟨z', s', st', cy', same, inv⟩ := place_both st cy parts sum
    (fun a ha => Nat.le_trans (binary a ha) (unit_fits st cy parts a ha)) off
  exact ⟨z', s', st', cy', same, by rw [inv]; exact binary⟩

/-- A second-row entry of at least two outside the old witness can
replace an attained minimum of one. -/
private theorem replace_one (cy : Cross c (other c z) k v j i H t) (one : t = 1)
    (yj : y j = other c z j) (kept : ∀ b ∈ H, y b = other c z b)
    {a : Fin m} (aj : a ≠ j) (ah : a ∉ H) (big : 2 ≤ y a) : AboveN y k v := by
  have nd : (j :: H).Nodup := List.nodup_cons.mpr ⟨cy.mi, cy.nd⟩
  have eq : (j :: H).map y = (j :: H).map (other c z) := by
    rw [List.map_cons, List.map_cons, yj, List.map_congr_left kept]
  have att : t ∈ (j :: H).map y := by rw [eq]; exact cy.att
  have cap : (↑((j :: H).map y).sum : Int) = v := by
    rw [eq, List.map_cons, List.sum_cons]
    exact cy.cap
  obtain ⟨p, hp, yp⟩ := List.mem_map.mp att
  have perm := List.perm_cons_erase hp
  have fresh : a ∉ (j :: H).erase p := fun h =>
    (List.mem_cons.mp (List.mem_of_mem_erase h)).elim aj ah
  refine ⟨a :: (j :: H).erase p, List.nodup_cons.mpr ⟨fresh, nd.erase p⟩,
    perm.length_eq.symm.trans cy.len, ?_⟩
  rw [(perm.map y).sum_nat, List.map_cons, List.sum_cons] at cap
  rw [List.map_cons, List.sum_cons]
  omega

/-- The two endpoints are untouched by redistribution. The original
one-unit transfer therefore raises the second witness by one. -/
private theorem post_transfer {z' : Row m}
    (st : Stage c z' R h k d u v E i j A s) (cy : Cross c (other c z) k v j i H t)
    (yj : other c z' j = other c z j) (kept : ∀ b ∈ H, other c z' b = other c z b) :
    ∃ w, Feasible c R w ∧ Transfer j i z' w ∧ AboveN (other c w) k v := by
  have pos := st.jump.pos
  have ne := st.frame.ij.symm
  obtain ⟨w, hw, wj, wi, off⟩ := fill_pair (B := [j, i]) (r := z')
    (s := z' j - 1) (t := z' i + 1) st.hz (by simp [ne]) (List.Perm.refl _)
    (fun _ _ => rfl) (by simp) (Nat.le_trans (Nat.sub_le _ _) (st.hz.1 j))
    st.jump.room (by simp; omega)
  have gain : other c w j = other c z j + 1 := by
    rw [← yj]
    have := st.hz.1 j
    unfold other
    omega
  have stable : ∀ b ∈ H, other c w b = other c z b := by
    intro b hb
    have bj : b ≠ j := fun e => cy.mi (e ▸ hb)
    have bi : b ≠ i := fun e => cy.mj (e ▸ hb)
    rw [← kept b hb]
    exact congrArg (c b - ·) (off b bj bi)
  refine ⟨w, hw, ⟨ne, by omega, wi, fun b bj bi => (off b bj bi).symm⟩,
    j :: H, List.nodup_cons.mpr ⟨cy.mi, cy.nd⟩, cy.len, ?_⟩
  rw [List.map_cons, List.sum_cons, gain, List.map_congr_left stable]
  have := cy.cap
  omega

/-- When t is one and some column has two units of spare capacity,
put at least two second-row units there. This reduces the situation
to a single failing row while preserving the endpoint transfer. -/
theorem concentrate_mass (st : Stage c z R h k d u v E i j A s)
    (cy : Cross c (other c z) k v j i H t) (parts : Parts E A H G U W)
    (one : t = 1) (mass : 2 ≤ (U.map (other c z)).sum) (room : ∃ a ∈ U, s + 2 ≤ c a) :
    ∃ z' s' w, Stage c z' R h k d u v E i j A s' ∧ Feasible c R w ∧ Transfer j i z' w ∧
      AboveN (other c z') k v ∧ AboveN (other c w) k v := by
  obtain ⟨a, au, space⟩ := room
  let lo : Row m := fun b => if b = a then 2 else 0
  let hi : Row m := fun b => c b - s
  have ok : ∀ b ∈ U, lo b ≤ hi b := by
    intro b _
    by_cases e : b = a
    · subst b
      simp only [lo, hi, ite_true]
      omega
    · simp [lo, e]
  have lower : (U.map lo).sum = 2 := by
    have zero : ∀ b ∈ U.erase a, lo b = 0 := by
      intro b hb
      have ne := (parts.nu.mem_erase_iff.mp hb).1
      simp [lo, ne]
    rw [((List.perm_cons_erase au).map lo).sum_nat, List.map_cons,
      List.sum_cons, List.map_congr_left (g := fun _ => 0) zero]
    simp [lo, List.map_const', List.sum_replicate_nat]
  have orig : ∀ b ∈ U, other c z b ≤ hi b := by
    intro b hb
    have := st.jump.high b ((parts.u b).mp hb).2.1
    unfold other hi
    omega
  obtain ⟨y, sum, bounds, outside⟩ := allocate_bounded parts.nu (other c z) lo hi _
    ok (lower ▸ mass) (mass_sum_le orig)
  obtain ⟨z', s', st', _, inv⟩ := place_first st parts sum (fun b hb => (bounds b hb).2) outside
  have yj : other c z' j = other c z j := by
    rw [inv]
    exact outside j (fun e => st.frame.mj ((parts.u j).mp e).1)
  have kept : ∀ b ∈ H, other c z' b = other c z b := by
    rw [inv]
    exact fun b hb => outside b (fun e => ((parts.u b).mp e).2.2 hb)
  have big : 2 ≤ other c z' a := by
    rw [inv]
    simpa [lo] using (bounds a au).1
  have aj : a ≠ j := fun e => st.frame.mj (e ▸ ((parts.u a).mp au).1)
  have before := replace_one cy one yj kept aj ((parts.u a).mp au).2.2 big
  obtain ⟨w, hw, tr, after⟩ := post_transfer st' cy yj kept
  exact ⟨z', s', w, st', hw, tr, before, after⟩

#print axioms rich_mass
#print axioms sparse_mass
#print axioms concentrate_mass

end Transfers
