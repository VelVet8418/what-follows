import Init

/-!
# Sharpness of the adaptive bound for two peaks

An independent formalization of the example family in ADAPTIVITY.md.
Only Lean's Init library is used. No enumeration of tables is required.
-/

namespace Adaptive

/-- A, B and C have totals 4, 3 and 3. Each candidate has total 2.
    U and V are the two unit months. -/
inductive Month (q : Nat) where
  | A | B | C | slot (i : Fin q) | U | V
  deriving DecidableEq

open Month

abbrev Row (q : Nat) := Month q → Nat

def slots (q : Nat) : List (Month q) := (List.finRange q).map slot

def months (q : Nat) : List (Month q) :=
  [A, B, C] ++ slots q ++ [U, V]

variable {q : Nat}

@[simp] theorem length_slots (q : Nat) : (slots q).length = q := by
  simp [slots]

@[simp] theorem length_months (q : Nat) : (months q).length = q + 5 := by
  simp [months]

@[simp] theorem mem_slots (i : Fin q) : slot i ∈ slots q := by
  simp [slots]

@[simp] theorem mem_months (i : Month q) : i ∈ months q := by
  cases i <;> simp [months]

theorem slots_nodup (q : Nat) : (slots q).Nodup := by
  apply List.pairwise_map.mpr
  exact (List.nodup_finRange q).imp (fun hne he => hne (Month.slot.inj he))

theorem months_nodup (q : Nat) : (months q).Nodup := by
  simp [months, List.nodup_append, slots_nodup, List.mem_append]
  <;> simp [slots]

theorem unasked (L : List (Month q)) (h : L.length < q + 5) :
    ∃ i : Month q, i ∉ L := by
  apply Classical.byContradiction
  intro hnone
  have hsub : months q ⊆ L := by
    intro i _
    exact Classical.byContradiction fun hi => hnone ⟨i, hi⟩
  have hle := (months_nodup q).length_le_of_subset hsub
  rw [length_months] at hle
  omega

def capacity : Row q
  | A => 4
  | B | C => 3
  | slot _ => 2
  | U | V => 1

theorem capacity_pos (i : Month q) : 0 < capacity i := by
  cases i <;> simp [capacity]

theorem capacity_max (i : Month q) : capacity i ≤ 4 := by
  cases i <;> simp [capacity]

def total (x : Row q) : Nat := ((months q).map x).sum

/-- The two model constraints. This permits *every* bounded row of total six. -/
def Feasible (x : Row q) : Prop := (∀ i, x i ≤ capacity i) ∧ total x = 6

def other (x : Row q) : Row q := fun i => capacity i - x i

/-- Two largest entries have sum above the cap iff some distinct pair does. -/
def Above (x : Row q) (cap : Nat) : Prop :=
  ∃ i j, i ≠ j ∧ cap < x i + x j

def Pass (x : Row q) : Prop := Above x 5 ∧ Above (other x) 5

/-! ## Bookkeeping for finite rows -/

theorem total_add (x y : Row q) :
    total (fun i => x i + y i) = total x + total y := by
  unfold total
  induction months q with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem total_mono {x y : Row q} (h : ∀ i, x i ≤ y i) : total x ≤ total y := by
  unfold total
  induction months q with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h i) ih

def single (i : Month q) (k : Nat) : Row q :=
  fun j => if j = i then k else 0

private theorem single_sum (L : List (Month q)) (i : Month q) (k : Nat)
    (h : L.Nodup) : (L.map (single i k)).sum = if i ∈ L then k else 0 := by
  induction L with
  | nil => simp
  | cons j L ih =>
    obtain ⟨hj, hL⟩ := List.nodup_cons.mp h
    rw [List.map_cons, List.sum_cons, ih hL]
    by_cases eq : i = j
    · subst j
      simp [single, hj]
    · simp [single, eq, Ne.symm eq]

@[simp] theorem total_single (i : Month q) (k : Nat) : total (single i k) = k := by
  unfold total
  rw [single_sum _ _ _ (months_nodup q)]
  simp

theorem capacity_total (q : Nat) : total (q := q) capacity = 2 * q + 12 := by
  simp [total, months, slots, Function.comp_def, capacity, List.map_const', List.sum_replicate_nat]
  omega

theorem other_total {x : Row q} (hx : Feasible x) :
    total (other x) = 2 * q + 6 := by
  have e : (fun i => x i + other x i) = capacity := by
    funext i
    unfold other
    exact Nat.add_sub_of_le (hx.1 i)
  have h := total_add x (other x)
  rw [e, capacity_total, hx.2] at h
  omega

theorem pair_bound {x : Row q} (hx : Feasible x) {i j : Month q} (hne : i ≠ j) :
    x i + x j ≤ 6 := by
  have h := total_mono (y := x) (x := fun k =>
      single i (x i) k + single j (x j) k) (by
    intro k
    by_cases hki : k = i
    · subst k; simp [single, hne]
    · by_cases hkj : k = j
      · subst k; simp [single, Ne.symm hne]
      · simp [single, hki, hkj])
  rw [total_add, total_single, total_single, hx.2] at h
  exact h

theorem triple_bound {x : Row q} (hx : Feasible x) {i j k : Month q}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    x i + x j + x k ≤ 6 := by
  have h := total_mono (y := x) (x := fun m =>
      single i (x i) m + single j (x j) m + single k (x k) m) (by
    intro m
    by_cases hmi : m = i
    · subst m; simp [single, hij, Ne.symm hki]
    · by_cases hmj : m = j
      · subst m; simp [single, Ne.symm hij, Ne.symm hkj]
      · by_cases hmk : m = k
        · subst m; simp [single, hki, hkj]
        · simp [single, hmi, hmj, hmk])
  rw [total_add, total_add, total_single, total_single, total_single, hx.2] at h
  exact h

theorem outside_pair {x : Row q} (hx : Feasible x) {i j k : Month q}
    (hij : i ≠ j) (h : 5 < x i + x j) (hki : k ≠ i) (hkj : k ≠ j) :
    x k = 0 := by
  have := triple_bound hx hij hki hkj
  omega


/-! ## The decision follows from the two distinct-pair tests -/

private theorem small_capacity {i : Month q} (hne : i ≠ A) : capacity i ≤ 3 := by
  cases i <;> simp_all [capacity]

private theorem three_index {i : Month q} (hne : i ≠ A) (h : 3 ≤ capacity i) :
    i = B ∨ i = C := by
  cases i <;> simp_all [capacity]

/-- If a witnessing pair omits A, it must be B and C. -/
theorem peak_cases {x : Row q} (bound : ∀ i, x i ≤ capacity i) (h : Above x 5) :
    (x B = 3 ∧ x C = 3) ∨ (3 ≤ x A ∧ ∃ j, j ≠ A ∧ 5 < x A + x j) := by
  obtain ⟨i, j, hij, hp⟩ := h
  by_cases hi : i = A
  · subst i
    have h3 := Nat.le_trans (bound j) (small_capacity (Ne.symm hij))
    exact Or.inr ⟨by omega, j, Ne.symm hij, hp⟩
  by_cases hj : j = A
  · subst j
    have h3 := Nat.le_trans (bound i) (small_capacity hij)
    exact Or.inr ⟨by omega, i, hij, by omega⟩
  have ci := small_capacity hi
  have cj := small_capacity hj
  have bi := bound i
  have bj := bound j
  left
  rcases three_index hi (by omega) with rfl | rfl <;>
    rcases three_index hj (by omega) with rfl | rfl <;>
    first | contradiction | constructor <;> omega

/-- Classification is proved for all feasible tables, independently of queries. -/
theorem pass_iff (hq : 2 ≤ q) {x : Row q} (hx : Feasible x) :
    Pass x ↔ (x B = 3 ∧ x C = 3) ∨ (x A = 4 ∧ ∃ i, x (slot i) = 2) := by
  constructor
  · intro hp
    rcases peak_cases hx.1 hp.1 with bc | ⟨ha, j, hj, hsum⟩
    · exact Or.inl bc
    have bound : ∀ i, other x i ≤ capacity i := fun _ => Nat.sub_le _ _
    rcases peak_cases bound hp.2 with ⟨hb, hc⟩ | ⟨hya, _⟩
    · simp [other, capacity] at hb hc
      have ca := hx.1 A
      have cj := hx.1 j
      simp [capacity] at ca
      right
      cases j with
      | A => contradiction
      | B | C => omega
      | slot i =>
        simp [capacity] at cj
        exact ⟨by omega, i, by omega⟩
      | U | V => simp [capacity] at cj; omega
    · simp [other, capacity] at hya
      omega
  · rintro (⟨hb, hc⟩ | ⟨ha, i, hi⟩)
    · let i : Fin q := ⟨0, by omega⟩
      have hsum : 5 < x B + x C := by omega
      have za : x A = 0 := outside_pair hx (by simp) hsum (by simp) (by simp)
      have zi : x (slot i) = 0 := outside_pair hx (by simp) hsum (by simp) (by simp)
      exact ⟨⟨B, C, by simp, hsum⟩, A, slot i, by simp,
        by simp [other, capacity, za, zi]⟩
    · have hsum : 5 < x A + x (slot i) := by omega
      have zb : x B = 0 := outside_pair hx (by simp) hsum (by simp) (by simp)
      have zc : x C = 0 := outside_pair hx (by simp) hsum (by simp) (by simp)
      exact ⟨⟨A, slot i, by simp, hsum⟩, B, C, by simp,
        by simp [other, capacity, zb, zc]⟩

def typeI (q : Nat) : Row q := fun m => single B 3 m + single C 3 m

def typeII (i : Fin q) : Row q := fun m => single A 4 m + single (slot i) 2 m

theorem typeI_feasible (q : Nat) : Feasible (typeI q) := by
  constructor
  · intro m
    cases m <;> simp [typeI, capacity, single]
  · unfold typeI
    rw [total_add, total_single, total_single]

theorem typeII_feasible (i : Fin q) : Feasible (typeII i) := by
  constructor
  · intro m
    cases m <;> simp [typeII, capacity, single]
    split <;> omega
  · unfold typeII
    rw [total_add, total_single, total_single]

theorem typeI_pass (hq : 2 ≤ q) : Pass (typeI q) :=
  (pass_iff hq (typeI_feasible q)).mpr (Or.inl ⟨rfl, rfl⟩)

theorem typeII_pass (hq : 2 ≤ q) (i : Fin q) : Pass (typeII i) :=
  (pass_iff hq (typeII_feasible i)).mpr (Or.inr ⟨rfl, i, by simp [typeII, single]⟩)

theorem supported_month (hq : 2 ≤ q) {m : Month q} (hu : m ≠ U) (hv : m ≠ V) :
    ∃ x : Row q, Feasible x ∧ Pass x ∧ 0 < x m := by
  cases m with
  | A =>
    let i : Fin q := ⟨0, by omega⟩
    exact ⟨_, typeII_feasible i, typeII_pass hq i, by simp [typeII, single]⟩
  | B | C => exact ⟨_, typeI_feasible q, typeI_pass hq, by simp [typeI, single]⟩
  | slot i => exact ⟨_, typeII_feasible i, typeII_pass hq i, by simp [typeII, single]⟩
  | U | V => contradiction


/-! ## Observations, certificates, and a change invisible off two months -/

/-- Repetitions are permitted and charged. Only the values on the list matter. -/
def Agree (L : List (Month q)) (x y : Row q) : Prop := ∀ i ∈ L, x i = y i

def Certifies (x : Row q) (L : List (Month q)) : Prop :=
  ∀ y, Feasible y → Agree L x y → (Pass x ↔ Pass y)

def Sufficient (L : List (Month q)) : Prop :=
  ∀ x, Feasible x → Certifies x L

/-- One common list serves all tables. -/
def FixedAtMost (q n : Nat) : Prop :=
  ∃ L : List (Month q), L.length ≤ n ∧ Sufficient L

/-- Here the list may depend on the table. -/
def CertificatesAtMost (q n : Nat) : Prop :=
  ∀ x : Row q, Feasible x → ∃ L : List (Month q), L.length ≤ n ∧ Certifies x L

theorem positive_elsewhere {x : Row q} (hx : Feasible x) (i : Month q) :
    ∃ j, j ≠ i ∧ 0 < x j := by
  apply Classical.byContradiction
  intro h
  have eq : x = single i (x i) := by
    funext j
    by_cases e : j = i
    · simp [single, e]
    · have hz := Nat.eq_zero_of_not_pos fun hp => h ⟨j, e, hp⟩
      simp [single, e, hz]
  have ht := congrArg total eq
  rw [hx.2, total_single] at ht
  have := Nat.le_trans (hx.1 i) (capacity_max i)
  omega

/-- On a passing row, any two distinct positive entries exhaust the total. -/
theorem positive_pair_full {x : Row q} (hx : Feasible x) (hp : Pass x)
    {i j : Month q} (hne : i ≠ j) (hi : 0 < x i) (hj : 0 < x j) :
    x i + x j = 6 := by
  obtain ⟨a, b, hab, hsum⟩ := hp.1
  have hab' := pair_bound hx hab
  have supp (k) (hk : 0 < x k) : k = a ∨ k = b := by
    by_cases e : k = a
    · exact Or.inl e
    right
    exact Classical.byContradiction fun ne =>
      Nat.ne_of_gt hk (outside_pair hx hab hsum e ne)
  rcases supp i hi with rfl | rfl <;>
    rcases supp j hj with rfl | rfl <;> first | contradiction | omega

theorem forced_pair {x y : Row q} (hx : Feasible x) (hy : Feasible y)
    {i j : Month q} (hne : i ≠ j) (hi : x i = y i) (hj : x j = y j)
    (h : x i + x j = 6) : x = y := by
  funext m
  by_cases e : m = i
  · exact e ▸ hi
  by_cases f : m = j
  · exact f ▸ hj
  have zx := outside_pair hx hne (by omega) e f
  have zy := outside_pair hy hne (by omega) e f
  exact zx.trans zy.symm

/-- In this family *any* distinct positive pair certifies its row, even on failure. -/
theorem positive_pair_certifies {x : Row q} (hx : Feasible x)
    {i j : Month q} (hne : i ≠ j) (hi : 0 < x i) (hj : 0 < x j) :
    Certifies x [i, j] := by
  intro y hy he
  have ei := he i (by simp)
  have ej := he j (by simp)
  constructor
  · intro hp
    have eq := forced_pair hx hy hne ei ej (positive_pair_full hx hp hne hi hj)
    exact eq ▸ hp
  · intro hp
    have sum := positive_pair_full hy hp hne (by omega) (by omega)
    have eq := forced_pair hy hx hne ei.symm ej.symm sum
    exact eq ▸ hp

theorem certificates_upper (q : Nat) : CertificatesAtMost q 2 := by
  intro x hx
  obtain ⟨i, _, hi⟩ := positive_elsewhere hx A
  obtain ⟨j, hji, hj⟩ := positive_elsewhere hx i
  exact ⟨[i, j], Nat.le_refl _, positive_pair_certifies hx (Ne.symm hji) hi hj⟩

/-- Shift one unit from i to j. -/
def move (x : Row q) (i j : Month q) : Row q := fun k =>
  if k = i then x k - 1 else if k = j then x k + 1 else x k

theorem move_feasible {x : Row q} (hx : Feasible x) {i j : Month q}
    (hi : 0 < x i) (hj : x j = 0) : Feasible (move x i j) := by
  have hne : i ≠ j := fun e => by subst j; omega
  constructor
  · intro m
    have bm := hx.1 m
    have pos := capacity_pos m
    unfold move
    split
    · omega
    · split
      · subst m; omega
      · exact bm
  · have eq : (fun m => move x i j m + single i 1 m) =
        (fun m => x m + single j 1 m) := by
      funext m
      by_cases hmi : m = i
      · subst m; simp [move, single, hne, Nat.sub_add_cancel hi]
      · by_cases hmj : m = j
        · subst m; simp [move, single, Ne.symm hne]
        · simp [move, single, hmi, hmj]
    have h := congrArg total eq
    rw [total_add, total_add, total_single, total_single, hx.2] at h
    omega

theorem move_fails {x : Row q} (hx : Feasible x) (hp : Pass x)
    {i j : Month q} (hi : 0 < x i) (hj : x j = 0) : ¬Pass (move x i j) := by
  obtain ⟨k, hki, hk⟩ := positive_elsewhere hx i
  have hne : i ≠ j := fun e => by subst j; omega
  have hkj : k ≠ j := fun e => by subst j; omega
  have hsum := positive_pair_full hx hp hki hk hi
  have hb := Nat.le_trans (hx.1 k) (capacity_max k)
  have hmi : 0 < move x i j i := by simp [move]; omega
  have hmj : 0 < move x i j j := by simp [move, Ne.symm hne]
  have hmk : 0 < move x i j k := by simp [move, hki, hkj, hk]
  intro hy
  have hv := move_feasible hx hi hj
  have full := positive_pair_full hv hy hne hmi hmj
  have zero := outside_pair hv hne (by omega) hki hkj
  omega

theorem move_agree {x : Row q} {i j : Month q} {L : List (Month q)}
    (hi : i ∉ L) (hj : j ∉ L) : Agree L x (move x i j) := by
  intro m hm
  have hmi : m ≠ i := fun e => hi (e ▸ hm)
  have hmj : m ≠ j := fun e => hj (e ▸ hm)
  simp [move, hmi, hmj]

/-- With at least three months unasked, there is room for a hidden empty month. -/
theorem unasked_empty {x : Row q} (hx : Feasible x) (hp : Pass x)
    {L : List (Month q)} (hL : L.length ≤ q + 2) : ∃ j, j ∉ L ∧ x j = 0 := by
  obtain ⟨a, b, hab, hsum⟩ := hp.1
  obtain ⟨j, hj⟩ := unasked (a :: b :: L) (by simp; omega)
  simp at hj
  exact ⟨j, hj.2.2, outside_pair hx hab hsum hj.1 hj.2.1⟩

theorem hidden_positive {x : Row q} (hx : Feasible x) (hp : Pass x)
    {L : List (Month q)} (hL : L.length ≤ q + 2) {i : Month q}
    (hi : 0 < x i) (hmiss : i ∉ L) : ¬Certifies x L := by
  obtain ⟨j, hj, hz⟩ := unasked_empty hx hp hL
  intro h
  exact move_fails hx hp hi hz
    ((h _ (move_feasible hx hi hz) (move_agree hmiss hj)).mp hp)


/-- Each passing row needs at least two observations. -/
theorem certificates_lower {x : Row q} (hx : Feasible x) (hp : Pass x)
    {L : List (Month q)} (h : Certifies x L) : 2 ≤ L.length := by
  obtain ⟨i, _, hi⟩ := positive_elsewhere hx A
  obtain ⟨j, hji, hj⟩ := positive_elsewhere hx i
  by_cases small : L.length ≤ 1
  · have short : L.length ≤ q + 2 := by omega
    have hsub : [j, i] ⊆ L := by
      intro k hk
      simp at hk
      rcases hk with rfl | rfl
      · exact Classical.byContradiction fun miss => hidden_positive hx hp short hj miss h
      · exact Classical.byContradiction fun miss => hidden_positive hx hp short hi miss h
    exact (show [j, i].Nodup from by simp [hji]).length_le_of_subset hsub
  · omega

theorem certificates_exact (hq : 2 ≤ q) (n : Nat) :
    CertificatesAtMost q n ↔ 2 ≤ n := by
  constructor
  · intro h
    obtain ⟨_, hl, hc⟩ := h _ (typeI_feasible q)
    exact Nat.le_trans (certificates_lower (typeI_feasible q) (typeI_pass hq) hc) hl
  · intro h x hx
    obtain ⟨L, hl, hc⟩ := certificates_upper q x hx
    exact ⟨L, Nat.le_trans hl h, hc⟩

/-! ## Fixed lists -/

/-- Query all months except the two unit months. -/
def fixedList (q : Nat) : List (Month q) := [A, B, C] ++ slots q

@[simp] theorem fixed_length (q : Nat) : (fixedList q).length = q + 3 := by
  simp [fixedList]

theorem fixed_sufficient (hq : 2 ≤ q) : Sufficient (fixedList q) := by
  intro x hx y hy he
  have ha := he A (by simp [fixedList])
  have hb := he B (by simp [fixedList])
  have hc := he C (by simp [fixedList])
  have hs (i : Fin q) := he (slot i) (by simp [fixedList])
  simp only [pass_iff hq hx, pass_iff hq hy, ha, hb, hc, hs]

/-- A shorter list hides a possible positive entry and an empty place to receive
    a unit. The two indistinguishable tables have opposite decisions. -/
theorem fixed_lower (hq : 2 ≤ q) {L : List (Month q)} (good : Sufficient L) :
    q + 3 ≤ L.length := by
  apply Classical.byContradiction
  intro h
  obtain ⟨m, hm⟩ := unasked (U :: V :: L) (by simp; omega)
  simp at hm
  obtain ⟨x, hx, hp, hi⟩ := supported_month hq hm.1 hm.2.1
  exact hidden_positive hx hp (by omega) hi hm.2.2 (good x hx)

theorem fixed_exact (hq : 2 ≤ q) (n : Nat) : FixedAtMost q n ↔ q + 3 ≤ n := by
  constructor
  · rintro ⟨L, hl, hg⟩
    exact Nat.le_trans (fixed_lower hq hg) hl
  · intro h
    exact ⟨fixedList q, by simpa using h, fixed_sufficient hq⟩


/-! ## Deterministic trees

An answer selects the next subtree. The branching function has an entry for
every natural number, including infeasible answers. Depth is bounded only
on feasible inputs. Neither the syntax nor the depth predicate bans repeats.
-/

inductive Tree (q : Nat) where
  | leaf (value : Bool)
  | ask (m : Month q) (next : Nat → Tree q)

def Tree.eval : Tree q → Row q → Bool
  | .leaf b, _ => b
  | .ask m next, x => (next (x m)).eval x

def Tree.path : Tree q → Row q → List (Month q)
  | .leaf _, _ => []
  | .ask m next, x => m :: (next (x m)).path x

def Tree.Solves (t : Tree q) : Prop :=
  ∀ x, Feasible x → (t.eval x = true ↔ Pass x)

def Tree.Within (t : Tree q) (n : Nat) : Prop :=
  ∀ x, Feasible x → (t.path x).length ≤ n

def AdaptiveAtMost (q n : Nat) : Prop :=
  ∃ t : Tree q, t.Solves ∧ t.Within n

/-- Scan the supplied list until a two is found. -/
def scan : List (Month q) → Tree q
  | [] => .leaf false
  | m :: L => .ask m fun a => if a = 2 then .leaf true else scan L

theorem scan_finds (L : List (Month q)) (x : Row q) :
    (scan L).eval x = true ↔ ∃ i ∈ L, x i = 2 := by
  induction L with
  | nil => simp [scan, Tree.eval]
  | cons m L ih =>
    by_cases h : x m = 2 <;> simp [scan, Tree.eval, h, ih]

theorem scan_length (L : List (Month q)) (x : Row q) :
    ((scan L).path x).length ≤ L.length := by
  induction L with
  | nil => simp [scan, Tree.path]
  | cons m L ih =>
    by_cases h : x m = 2 <;> simp [scan, Tree.path, h, ih]

/-- Ask A. Answer zero leads to B and C. Answer four leads to the candidates.
    All other answers terminate immediately. -/
def decisionTree (q : Nat) : Tree q :=
  .ask A fun a =>
    if a = 0 then .ask B fun b => .ask C fun c => .leaf (decide (b = 3 ∧ c = 3))
    else if a = 4 then scan (slots q)
    else .leaf false

theorem decisionTree_solves (hq : 2 ≤ q) : (decisionTree q).Solves := by
  intro x hx
  have zeros : x B = 3 ∧ x C = 3 → x A = 0 := by
    rintro ⟨hb, hc⟩
    exact outside_pair hx (i := B) (j := C) (by simp) (by omega) (by simp) (by simp)
  rw [pass_iff hq hx]
  by_cases h : x A = 0
  · simp [decisionTree, Tree.eval, h]
  · have noBC := mt zeros h
    by_cases e : x A = 4
    · simp [decisionTree, Tree.eval, e, noBC, scan_finds, slots]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, hi⟩
        exact ⟨i, hi⟩
      · rintro ⟨i, hi⟩
        exact ⟨slot i, ⟨i, rfl⟩, hi⟩
    · simp [decisionTree, Tree.eval, h, e, noBC]

theorem decisionTree_length (hq : 2 ≤ q) (x : Row q) :
    ((decisionTree q).path x).length ≤ q + 1 := by
  by_cases h : x A = 0
  · simp [decisionTree, Tree.path, h, hq]
  · by_cases e : x A = 4
    · simpa [decisionTree, Tree.path, e] using scan_length (slots q) x
    · simp [decisionTree, Tree.path, h, e]

/-- Following any tentative answer row for n steps suffices to reproduce the
    output on a matching row that terminates in at most n questions. The
    tentative row need not be feasible and its path need not end by n. -/
theorem Tree.eval_of_prefix (t : Tree q) (z x : Row q) (n : Nat)
    (bound : (t.path x).length ≤ n) (he : Agree ((t.path z).take n) z x) :
    t.eval z = t.eval x := by
  induction t generalizing n with
  | leaf => rfl
  | ask m next ih =>
    cases n with
    | zero => simp [Tree.path] at bound
    | succ k =>
      rw [Tree.path, List.take_succ_cons] at he
      have hm := he m (by simp)
      rw [Tree.path, List.length_cons] at bound
      rw [Tree.eval, Tree.eval, hm]
      apply ih (x m) k (Nat.le_of_succ_le_succ bound)
      rw [← hm]
      intro i hi
      exact he i (List.mem_cons_of_mem m hi)

theorem Tree.prefix_certifies {t : Tree q} {n : Nat} (hs : t.Solves)
    (hd : t.Within n) {z x : Row q} (hx : Feasible x)
    (he : Agree ((t.path z).take n) z x) : Certifies x ((t.path z).take n) := by
  intro y hy he'
  have hy' : Agree ((t.path z).take n) z y :=
    fun i hi => (he i hi).trans (he' i hi)
  rw [← hs x hx, ← hs y hy, ← t.eval_of_prefix z x n (hd x hx) he,
    ← t.eval_of_prefix z y n (hd y hy) hy']


/-! ## A direct adversary for the adaptive lower bound -/

/-- Reply four at A and zero elsewhere. The complete script is infeasible. -/
def script (q : Nat) : Row q := single A 4

private theorem only_slots {L : List (Month q)} (hL : L.length ≤ q)
    (hall : ∀ i, slot i ∈ L) (m : Month q) (hm : m ∈ L) : m ∈ slots q := by
  apply Classical.byContradiction
  intro h
  have hs : m :: slots q ⊆ L := by
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hm
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hj
      exact hall i
  have hn := List.nodup_cons.mpr ⟨h, slots_nodup q⟩
  have hl := hn.length_le_of_subset hs
  rw [List.length_cons, length_slots] at hl
  omega

/-- For every prefix of at most q questions, some passing completion agrees
    with the script and still has an unasked positive entry. -/
theorem script_ambiguous (hq : 2 ≤ q) {L : List (Month q)} (hL : L.length ≤ q) :
    ∃ x : Row q, Feasible x ∧ Pass x ∧ Agree L (script q) x ∧ ¬Certifies x L := by
  have short : L.length ≤ q + 2 := by omega
  by_cases hall : ∀ i, slot i ∈ L
  · have hidden : B ∉ L := by
      intro hb
      have := only_slots hL hall B hb
      simp [slots] at this
    refine ⟨_, typeI_feasible q, typeI_pass hq, ?_,
      hidden_positive (typeI_feasible q) (typeI_pass hq) short
        (i := B) (by simp [typeI, single]) hidden⟩
    intro m hm
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp (only_slots hL hall m hm)
    simp [typeI, script, single]
  · have missed : ∃ i, slot i ∉ L := by
      apply Classical.byContradiction
      intro h
      exact hall fun i => Classical.byContradiction fun hi => h ⟨i, hi⟩
    obtain ⟨i, hidden⟩ := missed
    refine ⟨_, typeII_feasible i, typeII_pass hq i, ?_,
      hidden_positive (typeII_feasible i) (typeII_pass hq i) short
        (i := slot i) (by simp [typeII, single]) hidden⟩
    intro m hm
    have ne : m ≠ slot i := fun e => hidden (e ▸ hm)
    simp [typeII, script, single, ne]

theorem adaptive_lower (hq : 2 ≤ q) {t : Tree q} {n : Nat} (hs : t.Solves)
    (hd : t.Within n) : q + 1 ≤ n := by
  apply Classical.byContradiction
  intro h
  have short : ((t.path (script q)).take n).length ≤ q := by
    rw [List.length_take]
    exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
  obtain ⟨x, hx, _, he, hc⟩ := script_ambiguous hq short
  exact hc (Tree.prefix_certifies hs hd hx he)

theorem adaptive_exact (hq : 2 ≤ q) (n : Nat) : AdaptiveAtMost q n ↔ q + 1 ≤ n := by
  constructor
  · rintro ⟨t, h, d⟩
    exact adaptive_lower hq h d
  · intro h
    exact ⟨decisionTree q, decisionTree_solves hq,
      fun x _ => Nat.le_trans (decisionTree_length hq x) h⟩

/-! ## Exact simultaneous budgets -/

theorem family_exact (q : Nat) (hq : 2 ≤ q) (n : Nat) :
    (FixedAtMost q n ↔ q + 3 ≤ n) ∧
    (AdaptiveAtMost q n ↔ q + 1 ≤ n) ∧
    (CertificatesAtMost q n ↔ 2 ≤ n) :=
  ⟨fixed_exact hq n, adaptive_exact hq n, certificates_exact hq n⟩

theorem seven_months (n : Nat) :
    (FixedAtMost 2 n ↔ 5 ≤ n) ∧
    (AdaptiveAtMost 2 n ↔ 3 ≤ n) ∧
    (CertificatesAtMost 2 n ↔ 2 ≤ n) :=
  family_exact 2 (by decide) n

/-- A budget is optimal when it suffices and every sufficient budget is at least as large. -/
def Optimal (budget : Nat → Prop) (k : Nat) : Prop :=
  budget k ∧ ∀ n, budget n → k ≤ n

theorem optimal_budgets (hq : 2 ≤ q) :
    Optimal (FixedAtMost q) (q + 3) ∧
    Optimal (AdaptiveAtMost q) (q + 1) ∧
    Optimal (CertificatesAtMost q) 2 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (fixed_exact hq _).mpr (Nat.le_refl _)
  · exact fun n => (fixed_exact hq n).mp
  · exact (adaptive_exact hq _).mpr (Nat.le_refl _)
  · exact fun n => (adaptive_exact hq n).mp
  · exact certificates_upper q
  · exact fun n => (certificates_exact hq n).mp

/-- The fixed and adaptive optima differ by exactly two. -/
theorem gap_two (hq : 2 ≤ q) {F D : Nat}
    (hf : Optimal (FixedAtMost q) F) (hd : Optimal (AdaptiveAtMost q) D) :
    F - D = 2 := by
  obtain ⟨hf', hd', _⟩ := optimal_budgets hq
  have ef := Nat.le_antisymm (hf.2 _ hf'.1) (hf'.2 _ hf.1)
  have ed := Nat.le_antisymm (hd.2 _ hd'.1) (hd'.2 _ hd.1)
  omega

/-! ## Realizing the caps as baseline shares, with a falling aggregate peak -/

def PeakEq (x : Row q) (p : Nat) : Prop :=
  (∃ i j, i ≠ j ∧ x i + x j = p) ∧ (∀ i j, i ≠ j → x i + x j ≤ p)

/-- For positive totals this compares the two largest entries as shares of
    their respective totals by cross multiplication. -/
def LargerShare (x b : Row q) : Prop :=
  ∃ i j, i ≠ j ∧ ∀ k l, k ≠ l →
    (b k + b l) * total x < (x i + x j) * total b

theorem larger_share_iff {x b : Row q} {p : Nat} (pos : 0 < total x)
    (same : total x = total b) (hb : PeakEq b p) :
    LargerShare x b ↔ Above x p := by
  obtain ⟨⟨k, l, hkl, he⟩, hmax⟩ := hb
  constructor
  · rintro ⟨i, j, hij, h⟩
    have hlt := h k l hkl
    rw [he, ← same] at hlt
    exact ⟨i, j, hij, Nat.lt_of_mul_lt_mul_right hlt⟩
  · rintro ⟨i, j, hij, h⟩
    refine ⟨i, j, hij, ?_⟩
    intro a d had
    rw [← same]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_lt (hmax a d had) h) pos

private theorem peak_AB (x : Row q) (ha : ∀ m, x m ≤ x A)
    (hb : ∀ m, m ≠ A → x m ≤ x B) : PeakEq x (x A + x B) := by
  refine ⟨⟨A, B, by simp, rfl⟩, ?_⟩
  intro i j hij
  by_cases hj : j = A
  · subst j
    have := hb i hij
    omega
  · exact Nat.add_le_add (ha i) (hb j hj)

/-- Baseline x uses k=0 and baseline y uses k=2. -/
def baseline (k : Nat) : Row q
  | A => 3
  | B => 2
  | C => 1
  | slot _ => k
  | U | V => 0

def baselineAggregate (q : Nat) : Row q := fun i => baseline 0 i + baseline 2 i

theorem baseline_total (q k : Nat) :
    total (q := q) (baseline k) = 6 + q * k := by
  simp [total, months, slots, Function.comp_def, baseline, List.map_const',
    List.sum_replicate_nat]
  omega

theorem baseline_peak (q k : Nat) (hk : k ≤ 2) :
    PeakEq (q := q) (baseline k) 5 := by
  apply peak_AB (baseline k)
  · intro m
    cases m <;> simp [baseline] <;> omega
  · intro m hm
    cases m <;> simp_all [baseline]

theorem aggregate_peaks (q : Nat) :
    PeakEq (baselineAggregate q) 10 ∧ PeakEq (q := q) capacity 7 := by
  constructor
  · apply peak_AB (baselineAggregate q)
    · intro m; cases m <;> simp [baselineAggregate, baseline]
    · intro m hm; cases m <;> simp_all [baselineAggregate, baseline]
  · apply peak_AB capacity
    · exact capacity_max
    · exact fun _ ne => small_capacity ne

theorem same_aggregate_total (q : Nat) :
    total (baselineAggregate q) = total (q := q) capacity := by
  unfold baselineAggregate
  rw [total_add, baseline_total, baseline_total, capacity_total]
  omega

theorem falling_share (q : Nat) : LargerShare (baselineAggregate q) capacity := by
  have same := same_aggregate_total q
  have pos : 0 < total (baselineAggregate q) := by rw [same, capacity_total]; omega
  obtain ⟨h10, h7⟩ := aggregate_peaks q
  rw [larger_share_iff pos same h7]
  obtain ⟨i, j, hij, he⟩ := h10.1
  exact ⟨i, j, hij, by omega⟩

/-- The new aggregate is capacity for every feasible table. The cap test is
    exactly simultaneous strict improvement of the two row shares. -/
theorem shares_on_every_table {x : Row q} (hx : Feasible x) :
    (fun i => x i + other x i) = capacity ∧
    LargerShare (baselineAggregate q) capacity ∧
    (Pass x ↔ LargerShare x (baseline 0) ∧ LargerShare (other x) (baseline 2)) := by
  have ht := hx.2
  have hy := other_total hx
  have eqx : total x = total (q := q) (baseline 0) := by rw [baseline_total]; omega
  have eqy : total (other x) = total (q := q) (baseline 2) := by rw [baseline_total]; omega
  refine ⟨funext fun i => Nat.add_sub_of_le (hx.1 i), falling_share q, ?_⟩
  rw [larger_share_iff (by omega) eqx (baseline_peak q 0 (by decide)),
      larger_share_iff (by omega) eqy (baseline_peak q 2 (by decide))]
  rfl

#print axioms family_exact
#print axioms seven_months
#print axioms decisionTree_solves
#print axioms adaptive_lower
#print axioms other_total
#print axioms optimal_budgets
#print axioms gap_two
#print axioms shares_on_every_table

end Adaptive
