import BJumpJoint
import BJumpPlace

/-!
# Boundary normalization for the two-batch bound

The smaller peak is the original minimum. The second-row witness is
valid before any reassignments. A companion already eligible for the
normal configuration is preserved.
-/

namespace Transfers.Batch

variable {m : Nat} {c z w : Row m} {R d : Nat} {u v : Int}
  {E L : List (Fin m)} {p i j a h : Fin m}

theorem normalize (s : Setup c R d u v E p L) (bd : Boundary p L i j)
    (jump : Jump c R u E z i j a) (hw : Feasible c R w)
    (tr : Transfer j i z w) (pass : Pass c u v w) :
    ∃ a' b h, Normal c R u v E p L a' b h (max (z a) (z i)) (min (z a) (z i)) ∧
      v < (↑(other c z b + other c z h) : Int) ∧
      (a ∈ E → a ≠ b → a ≠ h → a' = a) ∧ (a ∈ E → z i < z a → a' = a) := by
  have before := JumpRule.second_before s bd jump hw tr pass
  obtain ⟨b, h, hb, hh, bh, test, strict⟩ := JumpRule.choose_second s jump before
  obtain ⟨a', normal, keep⟩ := JumpRule.place s bd jump hb hh bh test strict
  exact ⟨a', b, h, normal, test, keep⟩

/-- Preserve the given overlapping witness when h has zero first-row
mass. The strict comparison of the original peaks is then impossible. -/
theorem normalize_overlap (s : Setup c R d u v E p L) (bd : Boundary p L i j)
    (jump : Jump c R u E z i j a) (ha : a ∈ E) (hh : h ∈ E) (ah : a ≠ h)
    (zero : z h = 0) (pass : v < (↑(other c z a + other c z h) : Int)) :
    ∃ a', Normal c R u v E p L a' a h (max (z a) (z i)) (min (z a) (z i)) := by
  have strict : ¬ z i < z a := by
    intro lt
    have := (JumpRule.overlap_forced s jump hh ah pass lt).1
    omega
  obtain ⟨a', normal, _⟩ := JumpRule.place s bd jump ha hh ah pass
    (fun lt => False.elim (strict lt))
  exact ⟨a', normal⟩

#print axioms normalize
#print axioms normalize_overlap

end Transfers.Batch
