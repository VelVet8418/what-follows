import Bound
import SevenMonths

/-!
# Sharpness in the indexed two-peak model

The examples of SevenMonths.lean use named months. The upper bound uses
Fin m. An explicit inverse pair of maps preserves feasible rows, peak tests,
observations, and complete query paths in both directions.
-/

namespace Transfers

/-- Index all labels in the supplied order. -/
structure Ranking {α : Type} (names : List α) (m : Nat) where
  label : Fin m → α
  index : α → Fin m
  label_index : ∀ k, label (index k) = k
  index_label : ∀ i, index (label i) = i
  enumeration : (List.finRange m).map label = names

namespace Ranking

variable {α : Type} {names : List α} {m : Nat}

/-- An exhaustive, duplicate-free list gives a computable ranking. -/
def ofList [DecidableEq α] (names : List α) (nd : names.Nodup)
    (all : ∀ k, k ∈ names) (len : names.length = m) : Ranking names m := by
  let bound (i : Fin m) : i.val < names.length := by rw [len]; exact i.isLt
  let label (i : Fin m) : α := names[i.val]'(bound i)
  let index (k : α) : Fin m := ⟨names.idxOf k, by
    rw [← len]
    exact List.idxOf_lt_length_of_mem (all k)⟩
  have left (k : α) : label (index k) = k :=
    List.getElem_idxOf (List.idxOf_lt_length_of_mem (all k))
  have inj (i j : Fin m) (h : label i = label j) : i = j := by
    have apart := List.pairwise_iff_getElem.mp nd
    apply Fin.ext
    rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
    · exact False.elim (apart _ _ (bound i) (bound j) lt h)
    · exact eq
    · exact False.elim (apart _ _ (bound j) (bound i) gt h.symm)
  refine ⟨label, index, left, fun i => inj _ _ (left _), ?_⟩
  apply List.ext_getElem (by simp [len])
  intro i hi hi'
  rw [List.getElem_map, List.getElem_finRange]
  rfl

variable (g : Ranking names m)

def encode (x : α → Nat) : Row m := fun i => x (g.label i)

@[simp] theorem encode_at (x : α → Nat) (k : α) : g.encode x (g.index k) = x k := by
  simp [encode, g.label_index]

@[simp] theorem index_list (L : List α) : (L.map g.index).map g.label = L := by
  simp [Function.comp_def, g.label_index]

theorem onto (y : Row m) : ∃ x : α → Nat, g.encode x = y := by
  refine ⟨fun k => y (g.index k), ?_⟩
  funext i
  simp [encode, g.index_label]

theorem sum_encode (x : α → Nat) : total (g.encode x) = (names.map x).sum := by
  have h := congrArg (List.map x) g.enumeration
  rw [List.map_map] at h
  exact congrArg List.sum h

theorem feasible (c x : α → Nat) (R : Nat) :
    Feasible (g.encode c) R (g.encode x) ↔
    (∀ k, x k ≤ c k) ∧ (names.map x).sum = R := by
  unfold Feasible
  rw [g.sum_encode]
  constructor
  · rintro ⟨bound, sum⟩
    exact ⟨fun k => by simpa using bound (g.index k), sum⟩
  · rintro ⟨bound, sum⟩
    exact ⟨fun i => bound (g.label i), sum⟩

theorem above (x : α → Nat) (cap : Nat) :
    Above (g.encode x) cap ↔ ∃ i j, i ≠ j ∧ cap < x i + x j := by
  constructor
  · rintro ⟨i, j, ne, high⟩
    have diff : g.label i ≠ g.label j := by
      intro eq
      apply ne
      simpa only [g.index_label] using congrArg g.index eq
    exact ⟨_, _, diff, by unfold encode at high; omega⟩
  · rintro ⟨i, j, ne, high⟩
    have diff : g.index i ≠ g.index j := by
      intro eq
      apply ne
      simpa only [g.label_index] using congrArg g.label eq
    exact ⟨_, _, diff, by rw [g.encode_at, g.encode_at]; omega⟩

theorem agree (Q : List (Fin m)) (x y : α → Nat) :
    Agree Q (g.encode x) (g.encode y) ↔ ∀ k ∈ Q.map g.label, x k = y k := by
  constructor
  · intro h k hk
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hk
    exact h i hi
  · intro h i hi
    exact h (g.label i) (List.mem_map_of_mem hi)

end Ranking

/-- Use the concrete order 4, 3, 3, q copies of 2, 1, 1. -/
def monthRank (q : Nat) : Ranking (Adaptive.months q) (q + 5) :=
  Ranking.ofList _ (Adaptive.months_nodup q) Adaptive.mem_months (Adaptive.length_months q)

def sharpCapacity (q : Nat) : Row (q + 5) := (monthRank q).encode Adaptive.capacity

namespace Sharpness

variable {q : Nat}

theorem feasible_iff (x : Adaptive.Row q) :
    Feasible (sharpCapacity q) 6 ((monthRank q).encode x) ↔ Adaptive.Feasible x :=
  (monthRank q).feasible Adaptive.capacity x 6

theorem vote_iff (x : Adaptive.Row q) :
    vote (sharpCapacity q) 5 5 ((monthRank q).encode x) = true ↔ Adaptive.Pass x := by
  rw [vote_true]
  exact and_congr ((monthRank q).above x 5) ((monthRank q).above (Adaptive.other x) 5)


/-- For all lists, including repeated questions, preservation of observed
    values identifies the certificates for a particular input. -/
theorem certifies_iff (Q : List (Fin (q + 5))) (x : Adaptive.Row q) :
    (∀ y, Feasible (sharpCapacity q) 6 y → Agree Q ((monthRank q).encode x) y →
      vote (sharpCapacity q) 5 5 ((monthRank q).encode x) = vote (sharpCapacity q) 5 5 y) ↔
    Adaptive.Certifies x (Q.map (monthRank q).label) := by
  constructor
  · intro h y hy he
    have equal := h _ ((feasible_iff y).mpr hy) (((monthRank q).agree Q x y).mpr he)
    rw [Bool.eq_iff_iff, vote_iff, vote_iff] at equal
    exact equal
  · intro h y hy he
    obtain ⟨w, rfl⟩ := (monthRank q).onto y
    rw [Bool.eq_iff_iff, vote_iff, vote_iff]
    exact h w ((feasible_iff w).mp hy) (((monthRank q).agree Q x w).mp he)

theorem sufficient_iff (Q : List (Fin (q + 5))) :
    Sufficient (sharpCapacity q) 6 (vote (sharpCapacity q) 5 5) Q ↔
    Adaptive.Sufficient (Q.map (monthRank q).label) := by
  constructor
  · intro h x hx
    apply (certifies_iff Q x).mp
    exact fun y hy => h _ y ((feasible_iff x).mpr hx) hy
  · intro h x y hx hy
    obtain ⟨w, rfl⟩ := (monthRank q).onto x
    exact (certifies_iff Q w).mpr (h w ((feasible_iff w).mp hx)) y hy

theorem fixed_minimum (hq : 2 ≤ q) :
    Minimum (sharpCapacity q) 6 (vote (sharpCapacity q) 5 5) (q + 3) := by
  constructor
  · intro Q good
    simpa using Adaptive.fixed_lower hq ((sufficient_iff Q).mp good)
  · refine ⟨(Adaptive.fixedList q).map (monthRank q).index, ?_, by simp⟩
    rw [sufficient_iff, Ranking.index_list]
    exact Adaptive.fixed_sufficient hq

/-- Both transformations keep the entire branching function on all answers. -/
def indexed : Adaptive.Tree q → Tree (q + 5)
  | .leaf b => .leaf b
  | .ask k next => .ask ((monthRank q).index k) fun a => indexed (next a)

def named : Tree (q + 5) → Adaptive.Tree q
  | .leaf b => .leaf b
  | .ask i next => .ask ((monthRank q).label i) fun a => named (next a)

theorem indexed_run (t : Adaptive.Tree q) (x : Adaptive.Row q) :
    (indexed t).eval ((monthRank q).encode x) = t.eval x ∧
    (indexed t).path ((monthRank q).encode x) = (t.path x).map (monthRank q).index := by
  induction t with
  | leaf => exact ⟨rfl, rfl⟩
  | ask k next ih =>
    simp only [indexed, Tree.eval, Tree.path, Ranking.encode_at, Adaptive.Tree.eval,
      Adaptive.Tree.path, List.map_cons, (ih (x k)).1, (ih (x k)).2, and_self]

theorem named_run (t : Tree (q + 5)) (x : Adaptive.Row q) :
    (named t).eval x = t.eval ((monthRank q).encode x) ∧
    (named t).path x = (t.path ((monthRank q).encode x)).map (monthRank q).label := by
  induction t with
  | leaf => exact ⟨rfl, rfl⟩
  | ask i next ih =>
    obtain ⟨result, trace⟩ := ih (x ((monthRank q).label i))
    exact ⟨result, congrArg (List.cons ((monthRank q).label i)) trace⟩

theorem adaptive_iff (q n : Nat) :
    AdaptiveAtMost (sharpCapacity q) 6 (vote (sharpCapacity q) 5 5) n ↔
    Adaptive.AdaptiveAtMost q n := by
  constructor
  · rintro ⟨t, solves, depth⟩
    refine ⟨named t, ?_, ?_⟩
    · intro x hx
      rw [(named_run t x).1, solves _ ((feasible_iff x).mpr hx), vote_iff]
    · intro x hx
      rw [(named_run t x).2, List.length_map]
      exact depth _ ((feasible_iff x).mpr hx)
  · rintro ⟨t, solves, depth⟩
    refine ⟨indexed t, ?_, ?_⟩
    · intro y hy
      obtain ⟨x, rfl⟩ := (monthRank q).onto y
      rw [(indexed_run t x).1, Bool.eq_iff_iff, vote_iff]
      exact solves _ ((feasible_iff x).mp hy)
    · intro y hy
      obtain ⟨x, rfl⟩ := (monthRank q).onto y
      rw [(indexed_run t x).2, List.length_map]
      exact depth _ ((feasible_iff x).mp hy)

theorem adaptive_minimum (hq : 2 ≤ q) :
    AdaptiveMinimum (sharpCapacity q) 6 (vote (sharpCapacity q) 5 5) (q + 1) := by
  have exactCost (n) := (adaptive_iff q n).trans (Adaptive.adaptive_exact hq n)
  exact ⟨(exactCost _).mpr (Nat.le_refl _), fun n => (exactCost n).mp⟩

end Sharpness


/-- The worst minimum certificate also transfers to the indexed problem. -/
theorem sharp_certificates {q : Nat} (hq : 2 ≤ q) (n : Nat) :
    (∀ x, Feasible (sharpCapacity q) 6 x → ∃ Q : List (Fin (q + 5)), Q.length ≤ n ∧
      ∀ y, Feasible (sharpCapacity q) 6 y → Agree Q x y →
        vote (sharpCapacity q) 5 5 x = vote (sharpCapacity q) 5 5 y) ↔ 2 ≤ n := by
  rw [← Adaptive.certificates_exact hq n]
  constructor
  · intro h x hx
    obtain ⟨Q, len, cert⟩ := h _ ((Sharpness.feasible_iff x).mpr hx)
    exact ⟨Q.map (monthRank q).label, by simpa using len,
      (Sharpness.certifies_iff Q x).mp cert⟩
  · intro h y hy
    obtain ⟨x, rfl⟩ := (monthRank q).onto y
    obtain ⟨Q, len, cert⟩ := h x ((Sharpness.feasible_iff x).mp hy)
    refine ⟨Q.map (monthRank q).index, by simpa using len, ?_⟩
    rw [Sharpness.certifies_iff, Ranking.index_list]
    exact cert

/-- This family uses the same decision, input set, and minima as two_peak_gap. -/
theorem sharp_family (q : Nat) (hq : 2 ≤ q) :
    ∃ c : Row (q + 5), (∀ i, 0 < c i) ∧ total c = 2 * q + 12 ∧
      Minimum c 6 (vote c 5 5) (q + 3) ∧ AdaptiveMinimum c 6 (vote c 5 5) (q + 1) := by
  refine ⟨sharpCapacity q, fun i => Adaptive.capacity_pos ((monthRank q).label i), ?_,
    Sharpness.fixed_minimum hq, Sharpness.adaptive_minimum hq⟩
  exact ((monthRank q).sum_encode Adaptive.capacity).trans (Adaptive.capacity_total q)

theorem sharp_seven_months :
    Minimum (sharpCapacity 2) 6 (vote (sharpCapacity 2) 5 5) 5 ∧
    AdaptiveMinimum (sharpCapacity 2) 6 (vote (sharpCapacity 2) 5 5) 3 :=
  ⟨Sharpness.fixed_minimum (by decide), Sharpness.adaptive_minimum (by decide)⟩

/-- At each fixed size m ≥ 7, a uniform bound k for the difference of the two
    optimal budgets exists exactly when k ≥ 2. Both row totals are positive. -/
theorem best_two_peak_constant (m k : Nat) (hm : 7 ≤ m) :
    (∀ c : Row m, (∀ i, 0 < c i) → ∀ R, 0 < R → R < total c →
      ∀ u v F D, Minimum c R (vote c u v) F →
        AdaptiveMinimum c R (vote c u v) D → F - D ≤ k) ↔ 2 ≤ k := by
  constructor
  · intro h
    let q := m - 5
    have hq : 2 ≤ q := by omega
    have size : q + 5 = m := by omega
    rw [← size] at h
    obtain ⟨c, pos, sum, fixed, adaptive⟩ := sharp_family q hq
    have := h c pos 6 (by decide) (by omega) 5 5 _ _ fixed adaptive
    omega
  · intro hk c _ R _ _ u v F D fixed adaptive
    exact Nat.le_trans (two_peak_gap fixed adaptive).2 hk

#print axioms sharp_certificates
#print axioms sharp_family
#print axioms sharp_seven_months
#print axioms best_two_peak_constant

end Transfers
