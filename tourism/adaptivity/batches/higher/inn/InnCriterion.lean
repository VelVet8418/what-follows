import MassTools

/-!
# Sharing one allocation across many reports

Work in residual units after removing the lower bounds. A family of
reports is a list of lists of positions. For sets (no repeats within a
list), a minimal binary cover is an inclusion-minimal transversal.

This module proves the allocation criterion. It does not formalize the
classification of read-once functions or a decision-tree bound.
-/

namespace Transfers.Inn

variable {m : Nat}

abbrev Reports (m : Nat) := List (List (Fin m))

def Hits (F : Reports m) (z : Row m) : Prop :=
  ∀ e ∈ F, 1 ≤ (e.map z).sum

def MinimalCover (F : Reports m) (z : Row m) : Prop :=
  (∀ i, z i ≤ 1) ∧ Hits F z ∧
  ∀ y : Row m, (∀ i, y i ≤ z i) → Hits F y → y = z

def ExactCovers (F : Reports m) : Prop :=
  ∀ z : Row m, MinimalCover F z → ∀ e ∈ F, (e.map z).sum = 1

def CanShare (F : Reports m) : Prop :=
  ∀ (c : Row m) (n : Nat), (∀ e ∈ F, n ≤ (e.map c).sum) →
    ∃ x : Row m, (∀ i, x i ≤ c i) ∧ ∀ e ∈ F, (e.map x).sum = n

private theorem positive_clip (e : List (Fin m)) (c : Row m)
    (pos : 1 ≤ (e.map c).sum) : 1 ≤ (e.map (fun i => min (c i) 1)).sum := by
  induction e with
  | nil => simp at pos
  | cons i e ih =>
    simp only [List.map_cons, List.sum_cons] at pos ⊢
    by_cases h : c i = 0
    · have := ih (by omega)
      omega
    · omega

private theorem total_strict (y z : Row m) (le : ∀ i, y i ≤ z i) (ne : y ≠ z) :
    total y < total z := by
  have lt : ∃ i, y i < z i := by
    apply Classical.byContradiction
    intro bad
    exact ne (funext fun i => Nat.le_antisymm (le i)
      (Nat.le_of_not_gt (fun h => bad ⟨i, h⟩)))
  obtain ⟨i, hi⟩ := lt
  have perm := List.perm_cons_erase (List.mem_finRange i)
  have rest := mass_sum_le (U := (List.finRange m).erase i) (fun j _ => le j)
  unfold total
  rw [(perm.map y).sum_nat, (perm.map z).sum_nat]
  simp only [List.map_cons, List.sum_cons]
  omega

private theorem shrink (F : Reports m) (z : Row m) (bin : ∀ i, z i ≤ 1) (hit : Hits F z) :
    ∃ y : Row m, (∀ i, y i ≤ z i) ∧ MinimalCover F y := by
  by_cases least : ∀ y : Row m, (∀ i, y i ≤ z i) → Hits F y → y = z
  · exact ⟨z, fun _ => Nat.le_refl _, bin, hit, least⟩
  · have smaller : ∃ y : Row m, (∀ i, y i ≤ z i) ∧ Hits F y ∧ y ≠ z := by
      apply Classical.byContradiction
      intro bad
      apply least
      intro y le hits
      exact Classical.byContradiction (fun ne => bad ⟨y, le, hits, ne⟩)
    obtain ⟨y, le, hits, ne⟩ := smaller
    obtain ⟨x, sub, hx⟩ := shrink F y (fun i => Nat.le_trans (le i) (bin i)) hits
    exact ⟨x, fun i => Nat.le_trans (sub i) (le i), hx⟩
termination_by total z
decreasing_by exact total_strict y z le ne

private theorem add_sum (e : List (Fin m)) (x y : Row m) :
    (e.map (fun i => x i + y i)).sum = (e.map x).sum + (e.map y).sum := by
  induction e with
  | nil => rfl
  | cons i e ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

/-- A binary obstruction at demand one detects every failure of universal sharing. -/
theorem allocation_criterion (F : Reports m) : CanShare F ↔ ExactCovers F := by
  constructor
  · intro share z hz
    obtain ⟨y, le, eq⟩ := share z 1 hz.2.1
    have hy := hz.2.2 y le (fun e he => Nat.le_of_eq (eq e he).symm)
    exact hy ▸ eq
  · intro exactHits c n
    induction n generalizing c with
    | zero =>
      intro _
      refine ⟨fun _ => 0, fun _ => Nat.zero_le _, ?_⟩
      intro e _
      suffices ∀ xs : List (Fin m), (xs.map (fun _ => 0 : Fin m → Nat)).sum = 0 from this e
      intro xs
      induction xs with
      | nil => rfl
      | cons _ _ ih => rw [List.map_cons, List.sum_cons, ih]
    | succ n ih =>
      intro enough
      let b : Row m := fun i => min (c i) 1
      have hits : Hits F b := fun e he =>
        positive_clip e c (Nat.le_trans (Nat.succ_pos n) (enough e he))
      obtain ⟨z, sub, hz⟩ := shrink F b (fun i => Nat.min_le_right _ _) hits
      have le : ∀ i, z i ≤ c i := fun i => Nat.le_trans (sub i) (Nat.min_le_left _ _)
      have residual : ∀ e ∈ F, n ≤ (e.map (other c z)).sum := by
        intro e he
        have := mass_other_sum (U := e) (fun i _ => le i)
        have := exactHits z hz e he
        have := enough e he
        omega
      obtain ⟨y, bound, eq⟩ := ih (other c z) residual
      refine ⟨fun i => z i + y i, ?_, ?_⟩
      · intro i
        change z i + y i ≤ c i
        have h := bound i
        unfold other at h
        have := le i
        omega
      · intro e he
        rw [add_sum, exactHits z hz e he, eq e he, Nat.add_comm]

/-- Shift by cell-specific floors when the required excess is common. -/
theorem with_floors (F : Reports m) (ok : ExactCovers F) (lo c : Row m) (n : Nat)
    (le : ∀ i, lo i ≤ c i)
    (enough : ∀ e ∈ F, (e.map lo).sum + n ≤ (e.map c).sum) :
    ∃ x : Row m, (∀ i, lo i ≤ x i ∧ x i ≤ c i) ∧
      ∀ e ∈ F, (e.map x).sum = (e.map lo).sum + n := by
  have fit : ∀ e ∈ F, n ≤ (e.map (other c lo)).sum := by
    intro e he
    have := mass_other_sum (U := e) (fun i _ => le i)
    have := enough e he
    omega
  obtain ⟨y, bound, eq⟩ := (allocation_criterion F).mpr ok (other c lo) n fit
  refine ⟨fun i => lo i + y i, ?_, ?_⟩
  · intro i
    change lo i ≤ lo i + y i ∧ lo i + y i ≤ c i
    have h := bound i
    unfold other at h
    have := le i
    omega
  · intro e he
    rw [add_sum, eq e he]

/-- Synthetic example. The three reports omit Monday, Friday and Saturday. -/
theorem third_report (f s u a : Nat) (hs : s ≤ 2) (hu : u ≤ 3)
    (first : f + s + u = 8) (second : s + u + a = 8) :
    9 ≤ f + u + a := by
  omega

/-- With Saturday's extra room there is a unique common ledger. -/
theorem repair (f s u a : Nat) (hs : s ≤ 3) (hu : u ≤ 3) :
    (f + s + u = 8 ∧ s + u + a = 8 ∧ f + u + a = 8) ↔
      (f = 3 ∧ s = 3 ∧ u = 2 ∧ a = 3) := by
  omega

#print axioms allocation_criterion
#print axioms with_floors
#print axioms third_report
#print axioms repair

end Transfers.Inn
