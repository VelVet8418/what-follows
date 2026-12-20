import DimCore
import DimSlots

/-!
# Redistributing an exclusive part at the shorter prefix

The witness-preserving operations are those in Mass, with Arena in place
of Stage. In the sparse case the binary list is served in query order.
This guarantees an unqueried zero whenever the group is not exhausted.
-/

namespace Transfers.Dimension

variable {m : Nat} {c z y : Row m} {R h k d s t : Nat} {u v : Int}
  {i j : Fin m} {E A H G U W Q : List (Fin m)}

/-- Redistributing the second row on U leaves the first witness at its cap
as long as every new entry of the first row on U is at least s. -/
private theorem place_first (st : Arena c z R h k d u v E i j A s)
    (parts : Parts E A H G U W) (sum : (U.map y).sum = (U.map (other c z)).sum)
    (limit : ∀ a ∈ U, y a ≤ c a - s) (off : ∀ a, a ∉ U → y a = other c z a) :
    ∃ z' s', Arena c z' R h k d u v E i j A s' ∧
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
private theorem place_both (st : Arena c z R h k d u v E i j A s)
    (cy : Cross c (other c z) k v j i H t) (parts : Parts E A H G U W)
    (sum : (U.map y).sum = (U.map (other c z)).sum)
    (limit : ∀ a ∈ U, y a ≤ min t (c a - s)) (off : ∀ a, a ∉ U → y a = other c z a) :
    ∃ z' s', Arena c z' R h k d u v E i j A s' ∧ Cross c (other c z') k v j i H t ∧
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

private theorem unit_fits (st : Arena c z R h k d u v E i j A s)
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
theorem distribute_rich (st : Arena c z R h k d u v E i j A s)
    (cy : Cross c (other c z) k v j i H t) (parts : Parts E A H G U W)
    (n : Nat) (size : n ≤ U.length) (mass : n ≤ (U.map (other c z)).sum) :
    ∃ z' s', Arena c z' R h k d u v E i j A s' ∧ Cross c (other c z') k v j i H t ∧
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

def binary (n len : Nat) : List Nat :=
  List.replicate n 1 ++ List.replicate (len-1-n) 0 ++ [0]

theorem binary_size {n l : Nat} (small : n < l) : (binary n l).length = l := by
  simp only [binary, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega

theorem distribute_sparse (st : Arena c z R h k d u v E i j A s)
    (cy : Cross c (other c z) k v j i H t) (parts : Parts E A H G U W)
    (mass : (U.map (other c z)).sum < U.length) (nq : Q.Nodup) :
    ∃ z' s', Arena c z' R h k d u v E i j A s' ∧ Cross c (other c z') k v j i H t ∧
      (∀ a, a ∉ U → z' a = z a) ∧
      (∀ a ∈ U, other c z' a ≤ 1) ∧
      Supplies U Q (binary (U.map (other c z)).sum U.length) (other c z') ∧
      (¬ U ⊆ Q → ∃ a ∈ U, a ∉ Q ∧ other c z' a = 0) := by
  let n := (U.map (other c z)).sum
  let L := List.replicate n 1 ++ List.replicate (U.length-1-n) 0
  have len : U.length = L.length + 1 := (binary_size mass).symm.trans (by simp [binary,L,n,Nat.add_assoc])
  obtain ⟨a,T,y,perm,hs,_,ya,last,off⟩ :=
    supply_last (L := L) (other c z) parts.nu nq len 0
  have vals : (U.map y).Perm (binary n U.length) :=
    (show (inOrder U Q).map y = binary n U.length from hs) ▸
      ((inOrder_perm parts.nu nq).symm.map y)
  have sum : (U.map y).sum = n := by
    rw [vals.sum_nat]
    simp [binary,List.sum_replicate_nat]
  have low (b) (hb : b ∈ U) : y b ≤ 1 := by
    have he := vals.mem_iff.mp (List.mem_map_of_mem (f := y) hb)
    simp [binary] at he
    omega
  obtain ⟨z',s',st',cy',same,inv⟩ := place_both st cy parts sum
    (fun b hb => Nat.le_trans (low b hb) (unit_fits st cy parts b hb)) off
  refine ⟨z',s',st',cy',same,?_⟩
  rw [inv]
  exact ⟨low,hs,fun sub => ⟨a,perm.subset List.mem_cons_self,fun mem => sub (last mem),ya⟩⟩

end Transfers.Dimension
