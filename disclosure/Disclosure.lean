import Std

/-!
A table records nonnegative integer amounts. Indexing is zero based.
The abstract bounds apply to any number of rows and columns.
A missing entry is interpreted as zero. The concrete examples require exactly 5 by 5.
-/
namespace Disclosure

abbrev Table := List (List Nat)

def item : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, j + 1 => item xs j

def row : Table → Nat → List Nat
  | [], _ => []
  | xs :: _, 0 => xs
  | _ :: t, i + 1 => row t i

def cell (t : Table) (i j : Nat) : Nat := item (row t i) j

def column : Table → Nat → Nat
  | [], _ => 0
  | xs :: t, j => item xs j + column t j

def total : Table → Nat
  | [] => 0
  | xs :: t => xs.sum + total t

theorem item_le_sum (xs : List Nat) (j : Nat) : item xs j ≤ xs.sum := by
  induction xs generalizing j with
  | nil => simp [item]
  | cons x xs ih =>
    cases j with
    | zero => simp [item]
    | succ j =>
      have h := ih j
      simp only [item, List.sum_cons]
      omega

theorem column_le_total (t : Table) (j : Nat) : column t j ≤ total t := by
  induction t with
  | nil => simp [column, total]
  | cons xs t ih =>
    exact Nat.add_le_add (item_le_sum xs j) ih

/-- Subtraction in Nat clips the lower bound at zero. -/
theorem cell_bounds (t : Table) (i j : Nat) :
    (row t i).sum + column t j - total t ≤ cell t i j ∧
    cell t i j ≤ min (row t i).sum (column t j) := by
  unfold cell
  induction t generalizing i with
  | nil => simp [row, column, total, item]
  | cons xs t ih =>
    have h := item_le_sum xs j
    cases i with
    | zero =>
      have h' := column_le_total t j
      simp only [row, total, column]
      omega
    | succ i =>
      have h' := ih i
      simp only [row, total, column]
      omega

/-- With all other rows and columns grouped, these inequalities are also sufficient. -/
theorem collapsed_iff (R C N x : Nat) :
    (∃ a b d : Nat, x + a = R ∧ x + b = C ∧ x + a + b + d = N) ↔
      (R + C - N ≤ x ∧ x ≤ min R C) := by
  constructor
  · rintro ⟨a, b, d, h₁, h₂, h₃⟩
    omega
  · intro h
    exact ⟨R - x, C - x, N - (x + (R - x) + (C - x)), by omega⟩

/-! The Apple case. Values are integer millions of US dollars.
Products are iPhone, Mac, iPad, Wearables/Home/Accessories and Services.
Columns are Americas, Europe, Greater China, Japan and Rest of Asia Pacific.
-/

structure Report where
  products : List Nat
  segments : List Nat
  grand : Nat

def fy24 : Report :=
  ⟨[201183, 29984, 26694, 37005, 96169], [167045, 101328, 66952, 25052, 30658], 391035⟩

def fy25 : Report :=
  ⟨[209586, 33708, 28023, 35686, 109158], [178353, 111032, 64377, 28703, 33696], 416161⟩

abbrev Fits (t : Table) (r : Report) : Prop :=
  (∀ i : Fin 5, (row t i.val).sum = item r.products i.val) ∧
  (∀ j : Fin 5, column t j.val = item r.segments j.val) ∧
  total t = r.grand ∧ t.length = 5 ∧
  (∀ i : Fin 5, row t i.val = [cell t i.val 0, cell t i.val 1, cell t i.val 2,
                               cell t i.val 3, cell t i.val 4])

def change (a b : Table) : Int := (cell b 0 2 : Int) - (cell a 0 2 : Int)

/-- Twelve other increases interpreted at integer reporting resolution. -/
abbrev OtherIncreases (a b : Table) : Prop :=
  cell a 0 0 < cell b 0 0 ∧ cell a 0 1 < cell b 0 1 ∧
  cell a 0 3 < cell b 0 3 ∧ cell a 0 4 < cell b 0 4 ∧
  cell a 1 1 < cell b 1 1 ∧ cell a 1 2 < cell b 1 2 ∧ cell a 1 4 < cell b 1 4 ∧
  cell a 2 3 < cell b 2 3 ∧
  cell a 4 0 < cell b 4 0 ∧ cell a 4 1 < cell b 4 1 ∧
  cell a 4 3 < cell b 4 3 ∧ cell a 4 4 < cell b 4 4

/-- The benchmark is the worldwide category share. The cap is in percentage points.
All comparisons use cross-multiplication with positive published denominators. -/
abbrev Mix (t : Table) (r : Report) (cap : Nat) : Prop :=
  ∀ i j : Fin 5,
    let x := cell t i.val j.val
    let R := item r.products i.val
    let C := item r.segments j.val
    let N := r.grand
    0 < x ∧
    if i.val = 0 ∧ j.val = 2 then
      C * (100 * R + 2 * N) ≤ 100 * N * x ∧ 100 * N * x ≤ C * (100 * R + cap * N)
    else
      100 * C * R ≤ N * (100 * x + 2 * C) ∧ 100 * N * x ≤ C * (100 * R + 2 * N)

abbrev Directed (a b : Table) : Prop := Fits a fy24 ∧ Fits b fy25 ∧ OtherIncreases a b

abbrev GreaterShare (t : Table) (r : Report) : Prop :=
  ∀ j : Fin 5, j.val ≠ 2 →
    cell t 0 j.val * item r.segments 2 < cell t 0 2 * item r.segments j.val

abbrev Scenario (a b : Table) (cap : Nat) : Prop :=
  Directed a b ∧ Mix a fy24 cap ∧ Mix b fy25 cap ∧ GreaterShare a fy24 ∧ GreaterShare b fy25

theorem phone_sum {t : Table} {r : Report} (h : Fits t r) :
    cell t 0 0 + (cell t 0 1 + (cell t 0 2 + (cell t 0 3 + cell t 0 4))) =
      item r.products 0 := by
  have hs := h.1 0
  rw [h.2.2.2.2 0] at hs
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hs
  exact hs

theorem published_bounds {a b : Table} (ha : Fits a fy24) (hb : Fits b fy25) :
    -66952 ≤ change a b ∧ change a b ≤ 64377 := by
  have h₁ := cell_bounds a 0 2
  have h₂ := cell_bounds b 0 2
  have h₃ : column a 2 = 66952 := ha.2.1 2
  have h₄ : column b 2 = 64377 := hb.2.1 2
  unfold change
  omega

theorem other_bounds {a b : Table} (h : Directed a b) :
    -66952 ≤ change a b ∧ change a b ≤ 8399 := by
  have h₀ := published_bounds h.1 h.2.1
  have h₁ : cell a 0 0 + (cell a 0 1 + (cell a 0 2 + (cell a 0 3 + cell a 0 4))) =
      201183 := phone_sum h.1
  have h₂ : cell b 0 0 + (cell b 0 1 + (cell b 0 2 + (cell b 0 3 + cell b 0 4))) =
      209586 := phone_sum h.2.1
  obtain ⟨g₀, g₁, g₃, g₄, _⟩ := h.2.2
  unfold change at *
  omega

theorem target_mix {t : Table} {r : Report} {cap : Nat} (h : Mix t r cap) :
    item r.segments 2 * (100 * item r.products 0 + 2 * r.grand) ≤
      100 * r.grand * cell t 0 2 ∧
    100 * r.grand * cell t 0 2 ≤
      item r.segments 2 * (100 * item r.products 0 + cap * r.grand) := by
  simpa using (h 0 2).2

theorem six_bounds {a b : Table} (h : Scenario a b 6) :
    -4754 ≤ change a b ∧ change a b ≤ 498 := by
  have ha := target_mix h.2.1
  have hb := target_mix h.2.2.1
  simp [fy24, fy25, item] at ha hb
  unfold change
  omega

theorem five_bounds {a b : Table} (h : Scenario a b 5) :
    -4084 ≤ change a b ∧ change a b ≤ -146 := by
  have ha := target_mix h.2.1
  have hb := target_mix h.2.2.1
  simp [fy24, fy25, item] at ha hb
  unfold change
  omega

/-! Explicit complete matrices. Each name corresponds to an entry in apple.json. -/

def base : Table :=
  [[85142, 51646, 36000, 12769, 15626],
   [13032, 7905, 4700, 1954, 2393],
   [11594, 7033, 4200, 1739, 2128],
   [15981, 9694, 6000, 2397, 2933],
   [41296, 25050, 16052, 6193, 7578]]

def down : Table :=
  [[90007, 54788, 34000, 14163, 16628],
   [14580, 9077, 4950, 2346, 2755],
   [12611, 7851, 3150, 2029, 2382],
   [13786, 9827, 6550, 2540, 2983],
   [47369, 29489, 15727, 7625, 8948]]

def flat : Table :=
  [[88007, 54788, 36000, 14163, 16628],
   [14580, 9077, 4950, 2346, 2755],
   [12611, 7851, 3150, 2029, 2382],
   [15786, 9827, 4550, 2540, 2983],
   [47369, 29489, 15727, 7625, 8948]]

def up : Table :=
  [[87757, 54788, 36250, 14163, 16628],
   [14580, 9077, 4950, 2346, 2755],
   [12611, 7851, 3150, 2029, 2382],
   [16036, 9827, 4300, 2540, 2983],
   [47369, 29489, 15727, 7625, 8948]]

def min24 : Table :=
  [[103698, 62902, 0, 15552, 19031],
   [10005, 6069, 10574, 1500, 1836],
   [8907, 5403, 9414, 1336, 1634],
   [12347, 7490, 13050, 1852, 2266],
   [32088, 19464, 33914, 4812, 5891]]

def max24 : Table :=
  [[69188, 41969, 66952, 10376, 12698],
   [15455, 9375, 0, 2318, 2836],
   [13759, 8346, 0, 2063, 2526],
   [19074, 11570, 0, 2861, 3500],
   [49569, 30068, 0, 7434, 9098]]

def min25 : Table :=
  [[113353, 64032, 0, 14703, 17498],
   [4000, 10500, 15000, 1000, 3208],
   [4000, 2000, 17523, 3000, 1500],
   [5000, 3500, 23500, 1800, 1886],
   [52000, 31000, 8354, 8200, 9604]]

def max25 : Table :=
  [[73620, 45832, 64377, 11848, 13909],
   [17090, 10639, 0, 2750, 3229],
   [14208, 8845, 0, 2286, 2684],
   [18093, 11263, 0, 2912, 3418],
   [55342, 34453, 0, 8907, 10456]]

def otherMax25 : Table :=
  [[85143, 51647, 44399, 12770, 15627],
   [14300, 9300, 4950, 2400, 2758],
   [12400, 7800, 2850, 2300, 2673],
   [15800, 9800, 3800, 2900, 3386],
   [50710, 32485, 8378, 8333, 9252]]

def floor24 : Table :=
  [[85356, 51646, 35786, 12769, 15626],
   [13032, 7905, 4700, 1954, 2393],
   [11594, 7033, 4200, 1739, 2128],
   [15767, 9694, 6214, 2397, 2933],
   [41296, 25050, 16052, 6193, 7578]]

def floor25 : Table :=
  [[89169, 55511, 33709, 14350, 16847],
   [14580, 9077, 4950, 2346, 2755],
   [12509, 7787, 3351, 2013, 2363],
   [14726, 9168, 6640, 2370, 2782],
   [47369, 29489, 15727, 7624, 8949]]

def capSix24 : Table :=
  [[83872, 50876, 38463, 12578, 15394],
   [13357, 8102, 4070, 2003, 2452],
   [11919, 7230, 3570, 1788, 2187],
   [16290, 9882, 5400, 2443, 2990],
   [41607, 25238, 15449, 6240, 7635]]

def capSix25 : Table :=
  [[87723, 54788, 36284, 14163, 16628],
   [14580, 9077, 4950, 2346, 2755],
   [12611, 7851, 3150, 2029, 2382],
   [16070, 9827, 4266, 2540, 2983],
   [47369, 29489, 15727, 7625, 8948]]

def capFive24 : Table :=
  [[84542, 50876, 37793, 12578, 15394],
   [13357, 8102, 4070, 2003, 2452],
   [11919, 7230, 3570, 1788, 2187],
   [15620, 9882, 6070, 2443, 2990],
   [41607, 25238, 15449, 6240, 7635]]

def capFive25 : Table :=
  [[88367, 54788, 35640, 14163, 16628],
   [14580, 9077, 4950, 2346, 2755],
   [12611, 7851, 3150, 2029, 2382],
   [15426, 9827, 4910, 2540, 2983],
   [47369, 29489, 15727, 7625, 8948]]

/-- All three directions occur even with the twelve remaining increases and the 2–6 test. -/
theorem decrease : Scenario base down 6 ∧ change base down = -2000 := by decide
theorem unchanged : Scenario base flat 6 ∧ change base flat = 0 := by decide
theorem increase : Scenario base up 6 ∧ change base up = 250 := by decide

/-- Attainment certifies sharpness of each universal bound above. -/
theorem published_min :
    Fits max24 fy24 ∧ Fits min25 fy25 ∧ change max24 min25 = -66952 := by decide
theorem published_max :
    Fits min24 fy24 ∧ Fits max25 fy25 ∧ change min24 max25 = 64377 := by decide

theorem other_min : Directed max24 min25 ∧ change max24 min25 = -66952 := by decide
theorem other_max : Directed base otherMax25 ∧ change base otherMax25 = 8399 := by decide

theorem six_min : Scenario capSix24 floor25 6 ∧ change capSix24 floor25 = -4754 := by decide
theorem six_max : Scenario floor24 capSix25 6 ∧ change floor24 capSix25 = 498 := by decide

theorem five_min : Scenario capFive24 floor25 5 ∧ change capFive24 floor25 = -4084 := by decide
theorem five_max : Scenario floor24 capFive25 5 ∧ change floor24 capFive25 = -146 := by decide

#print axioms published_bounds
#print axioms other_bounds
#print axioms six_bounds
#print axioms five_bounds
#print axioms decrease
#print axioms unchanged
#print axioms increase
#print axioms published_min
#print axioms published_max
#print axioms other_min
#print axioms other_max
#print axioms six_min
#print axioms six_max
#print axioms five_min
#print axioms five_max

end Disclosure
