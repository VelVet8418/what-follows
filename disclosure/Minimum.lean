import Disclosure

/-!
Minimum supplementary publication in the two menus described in MINIMAL.md.
Each fixed plan must distinguish all feasible pairs of years in the 2–6 scenario.
The original directional statement about the target is excluded.
-/
namespace Disclosure.Minimum

set_option synthInstance.maxSize 2048

abbrev World := Table × Table
abbrev Position := Fin 5 × Fin 5
abbrev Slot := Fin 2 × Position
abbrev Valid (w : World) := Scenario w.1 w.2 6
def direction (w : World) : Int := (change w.1 w.2).sign

abbrev Other (q : Position) : Prop := q.1.val ≠ 0 ∨ q.2.val ≠ 2

def level (w : World) (s : Slot) : Nat :=
  cell (if s.1.val = 0 then w.1 else w.2) s.2.1.val s.2.2.val

def delta (w : World) (q : Position) : Int := (level w (1, q) : Int) - (level w (0, q) : Int)

/-- A fixed list succeeds if equal answers always imply equal directions. -/
def Determines {Q A : Type} (read : World → Q → A) (plan : List Q) : Prop :=
  ∀ u v : World, Valid u → Valid v →
    (∀ q ∈ plan, read u q = read v q) → direction u = direction v

abbrev LevelPlan (plan : List Slot) : Prop :=
  (∀ q ∈ plan, Other q.2) ∧ Determines level plan

abbrev ChangePlan (plan : List Position) : Prop :=
  (∀ q ∈ plan, Other q) ∧ Determines delta plan

/-- A list covering all n labels, even if it contains duplicates, has length at least n. -/
theorem cover_count {n : Nat} (xs : List Nat)
    (covers : ∀ i : Fin n, i.val ∈ xs) : n ≤ xs.length := by
  induction n generalizing xs with
  | zero => omega
  | succ n ih =>
    have hx : n ∈ xs := covers ⟨n, Nat.lt_succ_self n⟩
    have rest : ∀ i : Fin n, i.val ∈ xs.erase n := by
      intro i
      rw [List.mem_erase_of_ne (Nat.ne_of_lt i.isLt)]
      exact covers ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have small := ih (xs.erase n) rest
    rw [List.length_erase_of_mem hx] at small
    have pos : 0 < xs.length := by cases xs <;> simp_all
    omega

/-- The partner column is the kth one after skipping Greater China. -/
def partner (k : Nat) := if k < 2 then k else k + 1

def move (t : Table) (k : Nat) (raiseTarget : Bool) : Table :=
  (List.range 5).map fun i => (List.range 5).map fun j =>
    let x := cell t i j
    let good := (i = 0 ∧ j = 2) ∨ (i = k + 1 ∧ j = partner k)
    let bad := (i = 0 ∧ j = partner k) ∨ (i = k + 1 ∧ j = 2)
    if good then (if raiseTarget then x + 1 else x - 1)
    else if bad then (if raiseTarget then x - 1 else x + 1)
    else x

/-- Labels 0–3 perturb the earlier year, and 4–7 perturb the later year. -/
def trial (k : Nat) (rises : Bool) : World :=
  if k < 4 then (move base k (!rises), flat)
  else (base, move flat (k - 4) rises)

/-- Each potential observation receives a single group label. -/
def group (q : Position) : Nat :=
  if q.1.val = 0 then
    if q.2.val < 2 then q.2.val else q.2.val - 1
  else q.1.val - 1

def annualGroup (s : Slot) : Nat := 4 * s.1.val + group s.2

set_option maxHeartbeats 1000000 in
theorem trial_check : ∀ k : Fin 8,
    Valid (trial k.val false) ∧ Valid (trial k.val true) ∧
    direction (trial k.val false) = -1 ∧ direction (trial k.val true) = 1 := by
  decide

set_option maxHeartbeats 1000000 in
theorem levels_agree : ∀ (k : Fin 8) (y : Fin 2) (i j : Fin 5),
    Other (i, j) → annualGroup (y, i, j) ≠ k.val →
    level (trial k.val false) (y, i, j) = level (trial k.val true) (y, i, j) := by
  decide

set_option maxHeartbeats 1000000 in
theorem deltas_agree : ∀ (k : Fin 4) (i j : Fin 5),
    Other (i, j) → group (i, j) ≠ k.val →
    delta (trial (k.val + 4) false) (i, j) = delta (trial (k.val + 4) true) (i, j) := by
  decide

/-- Every successful fixed plan contains an annual query in each of eight groups. -/
theorem levels_lower {plan : List Slot} (h : LevelPlan plan) : 8 ≤ plan.length := by
  suffices small : 8 ≤ (plan.map annualGroup).length by simpa using small
  apply cover_count
  intro k
  apply Classical.byContradiction
  intro missed
  obtain ⟨low, high, s₀, s₁⟩ := trial_check k
  have same := h.2 _ _ low high (by
    intro q hq
    have neq : annualGroup q ≠ k.val := by
      intro eq
      exact missed (List.mem_map.mpr ⟨q, hq, eq⟩)
    exact levels_agree k q.1 q.2.1 q.2.2 (h.1 q hq) neq)
  rw [s₀, s₁] at same
  omega

/-- Perturbations of FY2025 alone require four distinct groups of change queries. -/
theorem changes_lower {plan : List Position} (h : ChangePlan plan) : 4 ≤ plan.length := by
  suffices small : 4 ≤ (plan.map group).length by simpa using small
  apply cover_count
  intro k
  apply Classical.byContradiction
  intro missed
  let idx : Fin 8 := ⟨k.val + 4, by omega⟩
  obtain ⟨low, high, s₀, s₁⟩ := trial_check idx
  have same := h.2 _ _ low high (by
    intro q hq
    have neq : group q ≠ k.val := by
      intro eq
      exact missed (List.mem_map.mpr ⟨q, hq, eq⟩)
    exact deltas_agree k q.1 q.2 (h.1 q hq) neq)
  rw [s₀, s₁] at same
  omega

/-- The four other iPhone changes determine the exact change at the target. -/
theorem row_identity (w : World) (h : Valid w) :
    change w.1 w.2 =
      8403 - delta w (0, 0) - delta w (0, 1) - delta w (0, 3) - delta w (0, 4) := by
  have ha : cell w.1 0 0 + (cell w.1 0 1 + (cell w.1 0 2 +
      (cell w.1 0 3 + cell w.1 0 4))) = 201183 := phone_sum h.1.1
  have hb : cell w.2 0 0 + (cell w.2 0 1 + (cell w.2 0 2 +
      (cell w.2 0 3 + cell w.2 0 4))) = 209586 := phone_sum h.1.2.1
  have j₃ : (3 : Fin 5).val = 3 := rfl
  have j₄ : (4 : Fin 5).val = 4 := rfl
  simp [change, delta, level, j₃, j₄]
  omega

def four : List Position := [(0, 0), (0, 1), (0, 3), (0, 4)]

def eight : List Slot :=
  (four.map (fun q => (0, q))) ++ (four.map (fun q => (1, q)))

theorem changes_upper : ChangePlan four := by
  constructor
  · decide
  intro u v hu hv eq
  unfold direction
  rw [row_identity u hu, row_identity v hv]
  rw [eq (0, 0) (by decide), eq (0, 1) (by decide),
      eq (0, 3) (by decide), eq (0, 4) (by decide)]

theorem levels_upper : LevelPlan eight := by
  constructor
  · decide
  intro u v hu hv eq
  refine changes_upper.2 u v hu hv ?_
  intro q hq
  have h₀ : (0, q) ∈ eight :=
    List.mem_append.mpr (.inl (List.mem_map.mpr ⟨q, hq, rfl⟩))
  have h₁ : (1, q) ∈ eight :=
    List.mem_append.mpr (.inr (List.mem_map.mpr ⟨q, hq, rfl⟩))
  unfold delta
  rw [eq (0, q) h₀, eq (1, q) h₁]

theorem minimum_levels :
    (∀ plan, LevelPlan plan → 8 ≤ plan.length) ∧
    (∃ plan, LevelPlan plan ∧ plan.length = 8) :=
  ⟨fun _ h => levels_lower h, eight, levels_upper, rfl⟩

theorem minimum_changes :
    (∀ plan, ChangePlan plan → 4 ≤ plan.length) ∧
    (∃ plan, ChangePlan plan ∧ plan.length = 4) :=
  ⟨fun _ h => changes_lower h, four, changes_upper, rfl⟩

#print axioms minimum_changes
#print axioms minimum_levels

end Disclosure.Minimum
