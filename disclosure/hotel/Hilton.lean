import Std

/-!
Hilton Worldwide Holdings Inc., FY2024 and FY2025.
All figures are integer USD millions except in the rounding theorem.
Report values and the reading of the policy are inputs to these implications.
-/
namespace Hilton

/-- The segment bridge and the two consolidated totals, in reporting units. -/
theorem reconciliation :
    (2622 + 427 + 290 : Int) = 3339 ∧ (3339 + 1255 : Int) = 4594 ∧
    (2806 + 437 + 332 : Int) = 3575 ∧ (3575 + 1233 : Int) = 4808 ∧
    (2600 + 369 + 290 : Int) = 3259 ∧ (3339 - 3259 : Int) = 50 + 30 ∧
    (2780 + 376 + 313 : Int) = 3469 ∧ (3575 - 3469 : Int) = 57 + 49 ∧
    (3259 + 1255 + 232 + 6428 : Int) = 11174 ∧
    (3469 + 1233 + 252 + 7085 : Int) = 12039 ∧
    (4594 + 232 + 6428 - 50 - 30 : Int) = 11174 ∧
    (4808 + 252 + 7085 - 57 - 49 : Int) = 12039 ∧
    (8779 + 2395 : Int) = 11174 ∧ (9523 + 2516 : Int) = 12039 := by decide

/-! Fee rows F, B and I are franchise and licensing, base and other management,
and incentive management. Each gap is entirely allocated to two nonnegative
deductions. The e column is elimination and the a column is amortization. -/

structure Split where
  eF : Int
  eB : Int
  eI : Int
  aF : Int
  aB : Int
  aI : Int

def Fits (t : Split) (gapF gapB gapI amort elim : Int) : Prop :=
  0 ≤ t.eF ∧ 0 ≤ t.eB ∧ 0 ≤ t.eI ∧ 0 ≤ t.aF ∧ 0 ≤ t.aB ∧ 0 ≤ t.aI ∧
  t.eF + t.aF = gapF ∧ t.eB + t.aB = gapB ∧ t.eI + t.aI = gapI ∧
  t.aF + t.aB + t.aI = amort ∧ t.eF + t.eB + t.eI = elim

def Fits24 (t : Split) := Fits t (2622 - 2600) (427 - 369) (290 - 290) 50 30
def Fits25 (t : Split) := Fits t (2806 - 2780) (437 - 376) (332 - 313) 57 49

def split24 (f : Int) : Split := ⟨f, 30 - f, 0, 22 - f, 28 + f, 0⟩
def split25 (f i : Int) : Split := ⟨f, 49 - f - i, i, 26 - f, 12 + f + i, 19 - i⟩

/-- The parameters are the entries eF and eI themselves, so recovery is unique. -/
theorem all24 (t : Split) :
    Fits24 t ↔ 0 ≤ t.eF ∧ t.eF ≤ 22 ∧ t = split24 t.eF := by
  cases t
  simp [Fits24, Fits, split24]
  intro hf
  constructor <;> intro h <;> omega

theorem all25 (t : Split) :
    Fits25 t ↔ 0 ≤ t.eF ∧ t.eF ≤ 26 ∧ 0 ≤ t.eI ∧ t.eI ≤ 19 ∧
      t = split25 t.eF t.eI := by
  cases t
  simp [Fits25, Fits, split25]
  intro hf
  constructor <;> intro h <;> omega

/-- Note 2 rules out amortization on incentive fees. -/
def Policy (t : Split) := t.aI = 0

/-- The franchise elimination restriction is a separate, optional assumption. -/
def Extra (t : Split) := Policy t ∧ t.eF = 0

theorem policy24 (t : Split) :
    Fits24 t ∧ Policy t ↔ 0 ≤ t.eF ∧ t.eF ≤ 22 ∧ t = split24 t.eF := by
  cases t
  simp [Fits24, Fits, Policy, split24]
  constructor <;> intro h <;> omega

theorem policy25 (t : Split) :
    Fits25 t ∧ Policy t ↔ 0 ≤ t.eF ∧ t.eF ≤ 26 ∧ t = split25 t.eF 19 := by
  cases t
  simp [Fits25, Fits, Policy, split25]
  constructor <;> intro h <;> omega

theorem extra24 (t : Split) : Fits24 t ∧ Extra t ↔ t = split24 0 := by
  cases t
  simp [Fits24, Fits, Extra, Policy, split24]
  constructor <;> intro h <;> omega

theorem extra25 (t : Split) : Fits25 t ∧ Extra t ↔ t = split25 0 19 := by
  cases t
  simp [Fits25, Fits, Extra, Policy, split25]
  constructor <;> intro h <;> omega

/-- The two example FY2025 elimination columns, with their amortization residuals. -/
theorem contrasting_examples :
    Fits25 ⟨0, 49, 0, 26, 12, 19⟩ ∧ ¬ Policy ⟨0, 49, 0, 26, 12, 19⟩ ∧
    Fits25 ⟨0, 30, 19, 26, 31, 0⟩ ∧ Policy ⟨0, 30, 19, 26, 31, 0⟩ := by
  unfold Fits25 Fits Policy
  decide

/-- Joint changes b and i in the elimination column, FY2025 less FY2024.
P represents the same optional restriction applied in each year. -/
def Possible (P : Split → Prop) (b i : Int) : Prop :=
  ∃ x y, (Fits24 x ∧ P x) ∧ (Fits25 y ∧ P y) ∧ y.eB - x.eB = b ∧ y.eI - x.eI = i

def Margins (_ : Split) : Prop := True

/-- The three elimination changes sum to the increase in the elimination total. -/
theorem balance (x y : Split) (hx : Fits24 x) (hy : Fits25 y) :
    y.eF - x.eF = 19 - (y.eB - x.eB) - (y.eI - x.eI) := by
  unfold Fits24 Fits at hx
  unfold Fits25 Fits at hy
  omega

/-- Marginal ranges alone hide the coupling of the two changes.
The franchise elimination change is 19 - b - i. -/
theorem joint (b i : Int) :
    Possible Margins b i ↔ 0 ≤ i ∧ i ≤ 19 ∧ -7 ≤ b + i ∧ b + i ≤ 41 := by
  constructor
  · rintro ⟨x, y, ⟨hx, _⟩, ⟨hy, _⟩, hb, hi⟩
    unfold Fits24 Fits at hx
    unfold Fits25 Fits at hy
    omega
  · intro h
    let f := max 0 (b + i - 19)
    let g := f + 19 - b - i
    refine ⟨split24 f, split25 g i, ?_, ?_, ?_⟩
    · rw [all24]
      simp [split24, Margins, f]
      omega
    · rw [all25]
      simp [split25, Margins, g, f]
      omega
    · simp only [split24, split25, g]
      omega

theorem joint_policy (b i : Int) :
    Possible Policy b i ↔ -26 ≤ b ∧ b ≤ 22 ∧ i = 19 := by
  constructor
  · rintro ⟨x, y, hx, hy, hb, hi⟩
    unfold Fits24 Fits Policy at hx
    unfold Fits25 Fits Policy at hy
    omega
  · intro h
    obtain ⟨x, y, ⟨hx, _⟩, ⟨hy, _⟩, hb, hi⟩ := (joint b i).2 (by omega)
    refine ⟨x, y, ⟨hx, ?_⟩, ⟨hy, ?_⟩, hb, hi⟩
    all_goals
      unfold Fits24 Fits at hx
      unfold Fits25 Fits at hy
      unfold Policy
      omega

theorem joint_extra (b i : Int) :
    Possible Extra b i ↔ b = 0 ∧ i = 19 := by
  simp only [Possible, extra24, extra25]
  constructor
  · rintro ⟨x, y, rfl, rfl, hb, hi⟩
    simp only [split24, split25] at hb hi
    omega
  · intro h
    refine ⟨_, _, rfl, rfl, ?_⟩
    simp only [split24, split25]
    omega

theorem base_change (b : Int) :
    (∃ i, Possible Margins b i) ↔ -26 ≤ b ∧ b ≤ 41 := by
  constructor
  · rintro ⟨i, hi⟩
    rw [joint] at hi
    omega
  · intro h
    exact ⟨max 0 (-7 - b), (joint _ _).2 (by omega)⟩

theorem incentive_change (i : Int) :
    (∃ b, Possible Margins b i) ↔ 0 ≤ i ∧ i ≤ 19 := by
  constructor
  · rintro ⟨b, hb⟩
    rw [joint] at hb
    omega
  · intro h
    exact ⟨0, (joint _ _).2 (by omega)⟩

theorem policy_base_change (b : Int) :
    (∃ i, Possible Policy b i) ↔ -26 ≤ b ∧ b ≤ 22 := by
  constructor
  · rintro ⟨i, hi⟩
    rw [joint_policy] at hi
    omega
  · intro h
    exact ⟨19, (joint_policy _ _).2 (by omega)⟩

theorem policy_incentive_change (i : Int) :
    (∃ b, Possible Policy b i) ↔ i = 19 := by
  constructor
  · rintro ⟨b, hb⟩
    exact ((joint_policy _ _).1 hb).2.2
  · intro h
    exact ⟨0, (joint_policy _ _).2 (by omega)⟩

/-! Rounding is a separate sensitivity analysis. The positive scale s measures
units per USD million. For example s = 100000000 permits cent resolution.
All inputs share this scale, so any common rational grid is allowed. -/

def Displays (s printed actual : Int) :=
  -s ≤ 2 * (actual - printed * s) ∧ 2 * (actual - printed * s) ≤ s

/-- Once amortization is excluded from incentive fees, the elimination is the
difference between the segment and consolidated figures. The displayed data
are allowed errors of at most half a million each, including endpoints. -/
theorem rounding (s seg24 con24 seg25 con25 e24 e25 : Int)
    (hs : 0 < s) (h₁ : Displays s 290 seg24) (h₂ : Displays s 290 con24)
    (h₃ : Displays s 332 seg25) (h₄ : Displays s 313 con25)
    (h24 : e24 = seg24 - con24) (h25 : e25 = seg25 - con25)
    (hn : 0 ≤ e24) :
    0 ≤ e24 ∧ e24 ≤ s ∧ 18 * s ≤ e25 ∧ e25 ≤ 20 * s ∧
    17 * s ≤ e25 - e24 ∧ e25 - e24 ≤ 20 * s ∧ 0 < e25 - e24 := by
  unfold Displays at *
  omega

/-! Six consolidated revenue types by two country groups. The second column
is the worldwide column minus the U.S. column, entry by entry. -/

structure Revenue where
  franchise : Int
  base : Int
  incentive : Int
  ownership : Int
  other : Int
  reimbursements : Int

def Revenue.total (x : Revenue) :=
  x.franchise + x.base + x.incentive + x.ownership + x.other + x.reimbursements

def world24 : Revenue := ⟨2600, 369, 290, 1255, 232, 6428⟩
def world25 : Revenue := ⟨2780, 376, 313, 1233, 252, 7085⟩

/-- Each cell in each country group is at least m. -/
def Geography (m : Int) (us world : Revenue) (domestic abroad : Int) : Prop :=
  m ≤ us.franchise ∧ m ≤ world.franchise - us.franchise ∧
  m ≤ us.base ∧ m ≤ world.base - us.base ∧
  m ≤ us.incentive ∧ m ≤ world.incentive - us.incentive ∧
  m ≤ us.ownership ∧ m ≤ world.ownership - us.ownership ∧
  m ≤ us.other ∧ m ≤ world.other - us.other ∧
  m ≤ us.reimbursements ∧ m ≤ world.reimbursements - us.reimbursements ∧
  us.total = domestic ∧ world.total - us.total = abroad

def Geo24 (us : Revenue) := Geography 0 us world24 8779 2395
def Geo25 (us : Revenue) := Geography 0 us world25 9523 2516

/-- Assign all rows except franchise and reimbursements to the U.S.
The reimbursement row absorbs the residual in each country group. -/
theorem us24 (x : Int) :
    (∃ us, Geo24 us ∧ us.franchise = x) ↔ 205 ≤ x ∧ x ≤ 2600 := by
  constructor
  · rintro ⟨us, h, hx⟩
    simp only [Geo24, Geography, world24, Revenue.total] at h
    omega
  · intro h
    refine ⟨⟨x, 369, 290, 1255, 232, 6633 - x⟩, ?_, rfl⟩
    simp [Geo24, Geography, world24, Revenue.total]
    omega

theorem us25 (x : Int) :
    (∃ us, Geo25 us ∧ us.franchise = x) ↔ 264 ≤ x ∧ x ≤ 2780 := by
  constructor
  · rintro ⟨us, h, hx⟩
    simp only [Geo25, Geography, world25, Revenue.total] at h
    omega
  · intro h
    refine ⟨⟨x, 376, 313, 1233, 252, 7349 - x⟩, ?_, rfl⟩
    simp [Geo25, Geography, world25, Revenue.total]
    omega

/-- Every integer in the interval has a complete pair of six-by-two tables. -/
theorem us_change (d : Int) :
    (∃ x y, Geo24 x ∧ Geo25 y ∧ y.franchise - x.franchise = d) ↔
      -2336 ≤ d ∧ d ≤ 2575 := by
  constructor
  · rintro ⟨x, y, hx, hy, hd⟩
    have h₁ := (us24 _).1 ⟨x, hx, rfl⟩
    have h₂ := (us25 _).1 ⟨y, hy, rfl⟩
    omega
  · intro h
    let a := max 205 (264 - d)
    obtain ⟨x, hx, ex⟩ := (us24 a).2 (by unfold a; omega)
    obtain ⟨y, hy, ey⟩ := (us25 (a + d)).2 (by unfold a; omega)
    exact ⟨x, y, hx, hy, by omega⟩

/-- Positive synthetic U.S. columns with all totals and the claimed changes. -/
def example24 : Revenue := ⟨2000, 300, 200, 900, 150, 5229⟩
def example25 (d : Int) : Revenue := ⟨2000 + d, 300, 200, 900, 150, 5973 - d⟩

theorem positive_examples (d : Int) (hd : -100 ≤ d ∧ d ≤ 100) :
    Geography 1 example24 world24 8779 2395 ∧
    Geography 1 (example25 d) world25 9523 2516 ∧
    (example25 d).franchise - example24.franchise = d := by
  simp [Geography, Revenue.total, world24, world25, example24, example25]
  omega

#print axioms reconciliation
#print axioms all24
#print axioms all25
#print axioms policy24
#print axioms policy25
#print axioms extra24
#print axioms extra25
#print axioms contrasting_examples
#print axioms balance
#print axioms joint
#print axioms joint_policy
#print axioms joint_extra
#print axioms base_change
#print axioms incentive_change
#print axioms policy_base_change
#print axioms policy_incentive_change
#print axioms rounding
#print axioms us24
#print axioms us25
#print axioms us_change
#print axioms positive_examples

end Hilton
