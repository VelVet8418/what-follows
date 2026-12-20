import Std

/- What Follows · Saarland. Each entry is an integer count in a published
   table or a mathematical completion. The source transcription, survey
   design and empirical meaning of concentration are outside Lean. -/
namespace Saarland

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- Zero-based month indices. -/
abbrev Month := Fin 12
abbrev Year := Month → Nat
def june : Month := 5
def july : Month := 6
def august : Month := 7

def annual (x : Year) : Nat := (List.ofFn x).sum
abbrev Capped (x : Year) (cap : Nat) := ∀ i j : Month, i ≠ j → x i + x j ≤ cap

/-- A generic cut. Three pair constraints suffice, no assumption on
    which months will win the two local rankings. -/
theorem twoGroupCut (x y : Year) (U V : Nat) (a b c : Month)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hx : Capped x U) (hy : Capped y V) :
    (x a + y a) + (x c + y c) + 2 * y b ≤ U + 2 * V := by
  have h1 := hx a c hac
  have h2 := hy a b hab
  have h3 := hy b c hbc
  omega

/-- Explicit rows are ordered January through December. -/
def oldD : Year := fun i =>
  [101518,108322,143358,148969,189890,190558,196494,222472,180427,178157,124143,113849][i.val]'i.isLt
def oldF : Year := fun i =>
  [21786,33052,31228,43643,46157,41612,66267,61992,40608,41755,32852,31182][i.val]'i.isLt
def oldAll : Year := fun i => oldD i + oldF i
def combined : Year := fun i =>
  [125758,138218,171700,205146,243140,264575,277713,301832,233229,238441,173495,163013][i.val]'i.isLt
def publishedD : Year := fun i =>
  [103772,96333,143499,161546,195133,221739,201006,229018,191062,197506,138467,128160][i.val]'i.isLt
def publishedF : Year := fun i =>
  [21986,41885,28201,43600,48007,42836,76707,72814,42167,40935,35028,34853][i.val]'i.isLt

abbrev Matches (x y : Year) := (∀ m, x m + y m = combined m) ∧
    annual x = 2007241 ∧ annual y = 529019

abbrev Peak (x : Year) (n : Nat) :=
  Capped x n ∧ ∃ i j : Month, i ≠ j ∧ x i + x j = n

theorem publishedPeaks :
    annual oldD = 1898157 ∧ annual oldF = 492134 ∧
    annual oldAll = 2390291 ∧ annual combined = 2536260 ∧
    Peak oldD 418966 ∧ Peak oldF 128259 ∧ Peak oldAll 547225 ∧
    Peak publishedD 450757 ∧ Peak publishedF 149521 ∧ Peak combined 579545 := by
  decide

theorem aggregateFalls :
    579545 * 2390291 < 547225 * 2536260 := by decide

/-- Multiplication across the two annual totals implements exact share comparisons. -/
theorem domCap (n : Nat) :
    n * 1898157 ≤ 418966 * 2007241 ↔ n ≤ 443043 := by omega
theorem forCap (n : Nat) :
    n * 492134 ≤ 128259 * 529019 ↔ n ≤ 137871 := by omega

abbrev BothSafe (x y : Year) := Capped x 443043 ∧ Capped y 137871

theorem actual : Matches publishedD publishedF ∧
    ¬ Capped publishedD 443043 ∧ ¬ Capped publishedF 137871 := by decide

theorem julyUpper (x y : Year) (hm : Matches x y) (hs : BothSafe x y) :
    y july ≤ 76189 := by
  have h := twoGroupCut x y _ _ june july august (by decide) (by decide) (by decide) hs.1 hs.2
  rw [hm.1 june, hm.1 august] at h
  change 264575 + 301832 + 2 * y july ≤ 443043 + 2 * 137871 at h
  omega

theorem julyForcesAnIncrease (x y : Year) (hm : Matches x y)
    (ans : y july = publishedF july) :
    ¬ Capped x 443043 ∨ ¬ Capped y 137871 := by
  change y july = 76707 at ans
  by_cases h : Capped x 443043
  · right
    intro hy
    have := julyUpper x y hm ⟨h, hy⟩
    omega
  · exact .inl h

def remainder (f : Year) : Year := fun i => combined i - f i

def boundary : Year := fun i =>
  [21986,41885,28201,43600,40811,61682,76189,61682,42167,40935,35028,34853][i.val]'i.isLt
theorem julySharp : Matches (remainder boundary) boundary ∧
    BothSafe (remainder boundary) boundary ∧ boundary july = 76189 := by decide

def alternate : Year := fun i =>
  [21986,41885,28201,43600,48007,54836,64707,72814,42167,40935,35028,34853][i.val]'i.isLt
def keepJune : Year := fun i =>
  [33986,41885,28201,43600,48007,42836,56707,80814,42167,40935,35028,34853][i.val]'i.isLt

/-- The first completion keeps ten of the released cells, the next keeps June. -/
theorem onlyJuly (m : Month) (hne : m ≠ july) :
    ∃ x y : Year, Matches x y ∧ BothSafe x y ∧ y m = publishedF m := by
  by_cases hj : m = june
  · subst m
    exact ⟨_, keepJune, (by decide : Matches (remainder keepJune) keepJune), by decide⟩
  · have same : ∀ k : Month, k ≠ june → k ≠ july → alternate k = publishedF k := by decide
    exact ⟨remainder alternate, alternate, by decide, by decide, same m hj hne⟩

/-- Seeing the three summer entries identifies both directions. -/
theorem threeEnough (x y : Year) (hm : Matches x y)
    (a : y june = publishedF june) (b : y july = publishedF july)
    (c : y august = publishedF august) :
    ¬ Capped x 443043 ∧ ¬ Capped y 137871 := by
  have u := hm.1 june
  have v := hm.1 august
  change y june = 42836 at a
  change y july = 76707 at b
  change y august = 72814 at c
  change x june + y june = 264575 at u
  change x august + y august = 301832 at v
  constructor
  · intro h
    have := h june august (by decide)
    omega
  · intro h
    have := h july august (by decide)
    omega

/-- Edits at two distinct months preserve both margins. -/
def move (a b : Month) (n : Nat) : Year := fun i =>
  if i = a then publishedF i + n else if i = b then publishedF i - n else publishedF i

theorem julyDoesNotNameTheGroup :
    (∃ x y : Year, Matches x y ∧ y july = publishedF july ∧
      Capped x 443043 ∧ ¬ Capped y 137871) ∧
    (∃ x y : Year, Matches x y ∧ y july = publishedF july ∧
      ¬ Capped x 443043 ∧ Capped y 137871) := by
  exact ⟨⟨remainder (move june 1 8000), move june 1 8000, by decide⟩,
         ⟨remainder (move 0 august 12000), move 0 august 12000, by decide⟩⟩

/-- A hidden summer month and a spare winter or spring month allow
    a completion in which one group does not rise. -/
def edit (a b : Month) : Year :=
  if a = june then move june b 8000 else move b a 12000

theorem editWorks (a b : Month) (ha : a = june ∨ a = july ∨ a = august)
    (hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) :
    Matches (remainder (edit a b)) (edit a b) ∧
    (Capped (remainder (edit a b)) 443043 ∨ Capped (edit a b) 137871) := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide

theorem editUnseen (a b m : Month) (ha : m ≠ a) (hb : m ≠ b) :
    edit a b m = publishedF m := by
  by_cases he : a = june
  · subst a
    simp [edit, move, ha, hb]
  · simp [edit, he, move, ha, hb]

/-- Three possibly repeated questions do not force both rises if they
    miss any summer month. Repetitions model one or two questions. -/
theorem threeNecessary (i j k : Month)
    (miss : ∃ a : Month, (a = june ∨ a = july ∨ a = august) ∧ i ≠ a ∧ j ≠ a ∧ k ≠ a) :
    ∃ x y : Year, Matches x y ∧ y i = publishedF i ∧ y j = publishedF j ∧
      y k = publishedF k ∧ (Capped x 443043 ∨ Capped y 137871) := by
  obtain ⟨a, ha, ia, ja, ka⟩ := miss
  have spare : ∃ b : Month, (b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) ∧ i ≠ b ∧ j ≠ b ∧ k ≠ b := by
    have finite : ∀ s t u : Month, ∃ b : Month, (b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) ∧
        s ≠ b ∧ t ≠ b ∧ u ≠ b := by decide
    exact finite i j k
  obtain ⟨b, hb, ib, jb, kb⟩ := spare
  obtain ⟨hm, safe⟩ := editWorks a b ha hb
  exact ⟨_, _, hm, editUnseen a b i ia ib, editUnseen a b j ja jb,
        editUnseen a b k ka kb, safe⟩

theorem twoAlwaysMiss (i j : Month) :
    ∃ a : Month, (a = june ∨ a = july ∨ a = august) ∧ i ≠ a ∧ j ≠ a ∧ i ≠ a := by
  have : ∀ s t : Month, ∃ a : Month,
      (a = june ∨ a = july ∨ a = august) ∧ s ≠ a ∧ t ≠ a ∧ s ≠ a := by decide
  exact this i j

#print axioms twoGroupCut
#print axioms publishedPeaks
#print axioms aggregateFalls
#print axioms domCap
#print axioms forCap
#print axioms actual
#print axioms julyUpper
#print axioms julyForcesAnIncrease
#print axioms julySharp
#print axioms onlyJuly
#print axioms threeEnough
#print axioms julyDoesNotNameTheGroup
#print axioms threeNecessary
#print axioms twoAlwaysMiss

end Saarland
