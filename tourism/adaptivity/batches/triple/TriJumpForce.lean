import TriJumpCharge
import TriJumpBalance

/-!
# Forcing a full disjoint triple

If at most two witness entries lie in E, enough unasked large donors
remain to pay the whole deficit of the list rule. With a full triple
the last overlap is excluded using the second direction of transfer.
-/

namespace Transfers.Triple.Jump

variable {m R t b d e : Nat} {c z w x y r : Row m} {u v : Int}
  {A E Y K C G D L M U W Q : List (Fin m)} {i j g f p a h : Fin m}

private theorem small_witness (s : Setup c R d u v E p L) (bd : Batch.Boundary p L i j)
    (hz : Feasible c R z) (jump : Cross c z 3 u i j A t) (guard : Guard c z v i j Y)
    (parts : Parts E A Y G U W) (count : d ≤ G.length + U.length)
    (balanced : Balanced z i A) : False := by
  have sub : U ⊆ A := fun {_} ha => ((parts.u _).mp ha).2.1
  have size := parts.nu.length_le_of_subset sub
  have := jump.len
  have := s.three
  have pos : G ≠ [] := List.length_pos_iff.mp (by omega)
  let K := U.filter fun a => decide (z a ≤ z i + 1)
  have nd : K.Nodup := List.filter_sublist.nodup parts.nu
  have ku : K ⊆ U := List.filter_sublist.subset
  have ka : K ⊆ A := fun {_} ha => sub (ku ha)
  have ch : One.Choice z i A U K (rest A K) :=
    ⟨detached jump.nd nd ka, ku, fun _ ha => of_decide_eq_true (List.mem_filter.mp ha).2⟩
  apply large_cost s bd hz jump guard parts ch pos
  intro Q short
  obtain ⟨a, ha, miss⟩ := untouched (Q := K ++ Q) parts.nu (by rw [List.length_append]; omega)
  rw [List.mem_append, not_or] at miss
  have big : z i + 1 < z a := Nat.lt_of_not_ge (fun le => miss.1
    (List.mem_filter.mpr ⟨ha, decide_eq_true le⟩))
  exact ⟨balanced a (sub ha) big, a, mem_rest.mpr ⟨sub ha, miss.1⟩, miss.2, big⟩

/-- A joint crossing is impossible. Every marked witness is entirely in E. -/
theorem forced (s : Setup c R d u v E p L) (bd : Batch.Boundary p L i j)
    (hz : Feasible c R z) (jump : Cross c z 3 u i j A t) (guard : Guard c z v i j Y) :
    Y.length = 3 ∧ Y ⊆ E := by
  obtain ⟨x, B, hx, cx, gx, be, xi, keep⟩ := locate s bd hz jump guard
  obtain ⟨y, hy, cy, gy, ready⟩ := balance s bd hx cx gx be
    (fun k hk ky => by rw [xi]; exact (keep k hk ky).1)
  obtain ⟨G, U, W, parts⟩ := parts_exists s.nd B Y
  have short : G.length + U.length < d :=
    Nat.lt_of_not_ge (small_witness s bd hy cy gy parts · ready)
  have count := parts.cover s.nd
  have := guard.data.2.1
  have := s.len
  have len : Y.length = 3 := by omega
  refine ⟨len, ?_⟩
  intro a ha
  apply Decidable.byContradiction
  intro miss
  have sub : E ⊆ G ++ U ++ Y.erase a := by
    intro k hk
    have ka : k ≠ a := fun eq => miss (eq ▸ hk)
    by_cases ky : k ∈ Y
    · exact List.mem_append_right _ ((List.mem_erase_of_ne ka).mpr ky)
    apply List.mem_append_left
    by_cases kb : k ∈ B
    · exact List.mem_append_right _ ((parts.u k).mpr ⟨hk, kb, ky⟩)
    · exact List.mem_append_left _ ((parts.g k).mpr ⟨hk, kb, ky⟩)
  have cnt := s.nd.length_le_of_subset sub
  rw [List.length_append, List.length_append, List.length_erase_of_mem ha] at cnt
  omega

/-- A shared large companion with positive second-row entry would force
at least one more question. All shared companions must already be large. -/
theorem disjoint (s : Setup c R d u v E p L) (bd : Batch.Boundary p L i j)
    (hz : Feasible c R z) (jump : Cross c z 3 u i j A t) (guard : Guard c z v i j Y)
    (len : Y.length = 3) (ye : Y ⊆ E)
    (shared : ∀ k ∈ A, k ∈ Y → z i + 1 < z k ∧ 0 < other c z k) :
    ∀ a ∈ A, a ∉ Y := by
  intro a ha ay
  obtain ⟨large, space⟩ := shared a ha ay
  obtain ⟨G, U, W, parts⟩ := parts_exists s.nd A Y
  have sub : U ⊆ A.erase a := by
    intro k hk
    obtain ⟨_, ka, ky⟩ := (parts.u k).mp hk
    exact (List.mem_erase_of_ne (fun (eq : k = a) => ky (eq.symm ▸ ay))).mpr ka
  have size := parts.nu.length_le_of_subset sub
  rw [List.length_erase_of_mem ha] at size
  have count := parts.cover s.nd
  have := jump.len
  have := s.len
  have := s.three
  have pos : G ≠ [] := List.length_pos_iff.mp (by omega)
  by_cases both : ∀ k ∈ A, z i + 1 < z k
  · have ch : One.Choice z i A U [] A := ⟨by simp, by simp, by simp⟩
    apply large_cost s bd hz jump guard parts ch pos
    intro Q short
    obtain ⟨h, hh, miss⟩ := untouched (Q := Q) jump.nd (by omega)
    exact ⟨fun k hk => Nat.le_of_lt (both k hk), h, hh, miss, both h hh⟩
  have ua : U ⊆ A := fun {_} hk => List.mem_of_mem_erase (sub hk)
  have bound (k) (hk : k ∈ U) : z k ≤ z i + 1 := by
    apply Nat.le_of_not_gt
    intro big
    have ka := (jump.nd.mem_erase_iff.mp (sub hk)).1
    have perm : [k, a].Perm A := perm_subset (by simp [ka]) jump.nd
      (by intro b hb; simp at hb; rcases hb with rfl | rfl; exact ua hk; exact ha)
      (by simp; omega)
    apply both
    intro b hb
    have choices := perm.mem_iff.mpr hb
    simp at choices
    rcases choices with rfl | rfl <;> assumption
  have ch : One.Choice z i A U U (rest A U) :=
    ⟨detached jump.nd parts.nu ua, .refl _, bound⟩
  have ac := mem_rest.mpr (show a ∈ A ∧ a ∉ U from
    ⟨ha, fun h => ((parts.u a).mp h).2.2 ay⟩)
  obtain ⟨h, hy, out⟩ := untouched (Q := A) guard.data.1 (by omega)
  have hw := (parts.w h).mpr ⟨ye hy, out, hy⟩
  exact overlap_cost s bd hz jump guard parts ch pos len ac ay large space hw (by omega)

#print axioms forced
#print axioms disjoint

end Transfers.Triple.Jump
