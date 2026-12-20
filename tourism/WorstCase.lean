import Certificates

/- Deterministic query complexity for the same 2025 margins. -/
namespace Saarland.WorstCase

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def put (y : Year) (a : Month) (v : Nat) : Year :=
  fun i => if i = a then v else y i

private theorem sumAdd {n : Nat} (x y : Fin n → Nat) :
    (List.ofFn (fun i => x i + y i)).sum = (List.ofFn x).sum + (List.ofFn y).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ, List.sum_cons]
    rw [ih (fun i => x i.succ) (fun i => y i.succ)]
    omega

private theorem sumSingle {n : Nat} (a : Fin n) (v : Nat) :
    (List.ofFn (fun i => if i = a then v else 0)).sum = v := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    cases a using Fin.cases with
    | zero =>
      have zeros (m : Nat) : (List.ofFn (fun _ : Fin m => (0 : Nat))).sum = 0 := by
        induction m with
        | zero => simp
        | succ m ih' => simp [List.ofFn_succ, ih']
      simp [List.ofFn_succ, Fin.succ_ne_zero, zeros]
    | succ i => simpa [List.ofFn_succ, Ne.symm (Fin.succ_ne_zero i)] using ih i

private theorem balance (y : Year) (a : Month) (v : Nat) :
    annual (put y a v) + y a = annual y + v := by
  let single := fun (n : Nat) (i : Month) => if i = a then n else 0
  have h : (fun i => put y a v i + single (y a) i) = (fun i => y i + single v i) := by
    funext i
    by_cases hi : i = a <;> simp [put, single, hi, Nat.add_comm]
  have eq := congrArg annual h
  unfold annual at eq
  rw [sumAdd (put y a v) (single (y a)), sumAdd y (single v)] at eq
  simp only [single, sumSingle] at eq
  exact eq

private theorem matchesOf (y : Year) (ht : annual y = 529019)
    (hb : ∀ i, y i ≤ 69000) : Matches (remainder y) y := by
  have hmin : ∀ i : Month, 69000 ≤ combined i := by decide
  have col (i) : remainder y i + y i = combined i :=
    Nat.sub_add_cancel (Nat.le_trans (hb i) (hmin i))
  have eq := congrArg annual (funext col)
  unfold annual at eq
  rw [sumAdd (remainder y) y] at eq
  change annual (remainder y) + annual y = annual combined at eq
  have hc : annual combined = 2536260 := by decide
  exact ⟨col, by omega, ht⟩

/-- Oracle path, before the two unobserved months are filled in. -/
def oracle (f : Month) : Year := put (fun _ => 39115) f 69000

/-- Use t = 0 for A, t = 1 for B. -/
def fill (f j k : Month) (t : Nat) : Year :=
  put (put (oracle f) j (68871 + t)) k (39113 - t)

private abbrev Allowed (f j : Month) :=
  ¬ ((f = july ∧ j = august) ∨ (f = august ∧ j = july))

private theorem orient : ∀ f j k : Month, j ≠ k → Allowed f j ∨ Allowed f k := by
  decide

private theorem fillBounds {f j k : Month} (fj : f ≠ j) (fk : f ≠ k) (jk : j ≠ k)
    (good : Allowed f j) (t : Nat) (ht : t ≤ 1) :
    let y := fill f j k t
    Matches (remainder y) y ∧ ¬ Capped (remainder y) 443043 ∧ Peak y (137871 + t) := by
  let y := fill f j k t
  have ff : y f = 69000 := by simp [y, fill, put, oracle, fj, fk]
  have jj : y j = 68871 + t := by simp [y, fill, put, jk]
  have low (i : Month) (hi : i ≠ f) (hj : i ≠ j) : y i ≤ 39115 := by
    by_cases hk : i = k
    · simp only [y, fill, put, hk, ite_true]
      omega
    · simp [y, fill, oracle, put, hi, hj, hk]
  have bound (i) : y i ≤ 69000 := by
    by_cases hi : i = f
    · simp [hi, ff]
    by_cases hj : i = j
    · rw [hj, jj]
      omega
    exact Nat.le_trans (low i hi hj) (by decide)
  have sum : annual y = 529019 := by
    have h₀ : annual (fun _ => 39115) = 469380 := by decide
    have h₁ := balance (fun _ => 39115) f 69000
    change annual (oracle f) + 39115 = _ at h₁
    have h₂ := balance (oracle f) j (68871 + t)
    have h₃ := balance (put (oracle f) j (68871 + t)) k (39113 - t)
    rw [show oracle f j = 39115 by simp [oracle, put, Ne.symm fj]] at h₂
    rw [show put (oracle f) j (68871 + t) k = 39115 by
      simp [oracle, put, Ne.symm jk, Ne.symm fk]] at h₃
    change annual y + 39115 = _ at h₃
    omega
  have hm := matchesOf y sum bound
  have outsider : (july ≠ f ∧ july ≠ j) ∨ (august ≠ f ∧ august ≠ j) := by
    have h : ∀ a b : Month, Allowed a b →
        (july ≠ a ∧ july ≠ b) ∨ (august ≠ a ∧ august ≠ b) := by decide
    exact h f j good
  have pair : y july + y august ≤ 108115 := by
    rcases outsider with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Nat.add_le_add (low july h h') (bound august)
    · exact Nat.add_le_add (bound july) (low august h h')
  have peak : y f + y j = 137871 + t := by rw [ff, jj, ← Nat.add_assoc]
  change Matches (remainder y) y ∧ ¬ Capped (remainder y) 443043 ∧ Peak y (137871 + t)
  refine ⟨hm, ?_, cappedByPair y f j _ (Nat.le_of_eq peak) ?_, f, j, fj, peak⟩
  · intro cap
    have hc := cap july august (by decide)
    have h₁ := hm.1 july
    have h₂ := hm.1 august
    change remainder y july + y july = 277713 at h₁
    change remainder y august + y august = 301832 at h₂
    omega
  · intro i hi hj
    have := low i hi hj
    omega

private theorem omitted (q : List Month) (hq : q.length < 12) : ∃ j, j ∉ q := by
  apply Classical.byContradiction
  intro absurd
  have sub : List.finRange 12 ⊆ q := by
    intro i _
    exact Classical.byContradiction fun hn => absurd ⟨i, hn⟩
  have h := (List.nodup_finRange 12).length_le_of_subset sub
  rw [List.length_finRange] at h
  omega

/-- Both completions have exactly the supplied answers along the observed path. -/
theorem adversary (q : List Month) (f : Month) (hf : f ∈ q) (hq : q.length ≤ 10) :
    ∃ y z : Year,
      Matches (remainder y) y ∧ Matches (remainder z) z ∧
      (∀ i, i ∈ q → y i = oracle f i) ∧ (∀ i, i ∈ q → z i = oracle f i) ∧
      Peak y 137871 ∧ Peak z 137872 ∧
      ¬ BothRise (remainder y) y ∧ BothRise (remainder z) z := by
  obtain ⟨a, ha⟩ := omitted q (by omega)
  obtain ⟨b, hb⟩ := omitted (a :: q) (by simp; omega)
  simp only [List.mem_cons, not_or] at hb
  have pair : ∃ j k, j ∉ q ∧ k ∉ q ∧ j ≠ k ∧ Allowed f j := by
    rcases orient f a b (Ne.symm hb.1) with h | h
    · exact ⟨a, b, ha, hb.2, Ne.symm hb.1, h⟩
    · exact ⟨b, a, hb.2, ha, hb.1, h⟩
  obtain ⟨j, k, hj, hk, jk, good⟩ := pair
  have fj : f ≠ j := fun eq => hj (eq ▸ hf)
  have fk : f ≠ k := fun eq => hk (eq ▸ hf)
  have agrees (t : Nat) (i) (hi : i ∈ q) : fill f j k t i = oracle f i := by
    have ij : i ≠ j := fun eq => hj (eq ▸ hi)
    have ik : i ≠ k := fun eq => hk (eq ▸ hi)
    simp [fill, put, ij, ik]
  obtain ⟨m₀, _, p₀⟩ := fillBounds fj fk jk good 0 (by decide)
  obtain ⟨m₁, d₁, p₁⟩ := fillBounds fj fk jk good 1 (by decide)
  refine ⟨_, _, m₀, m₁, agrees 0, agrees 1, p₀, p₁, fun h => h.2 p₀.1, d₁, ?_⟩
  intro cap
  obtain ⟨u, v, ne, eq⟩ := p₁.2
  have := cap u v ne
  omega

/-- A deterministic decision tree with at most n questions on any path.
    Each reply is the foreign count. The combined count fixes the domestic one. -/
inductive Plan : Nat → Type where
  | done {n : Nat} (answer : Bool) : Plan n
  | ask {n : Nat} (i : Month) (next : Nat → Plan n) : Plan (n + 1)

def Plan.run {n : Nat} (p : Plan n) (y : Year) : Bool :=
  match p with
  | .done b => b
  | .ask i next => (next (y i)).run y

def Plan.path {n : Nat} (p : Plan n) (y : Year) : List Month :=
  match p with
  | .done _ => []
  | .ask i next => i :: (next (y i)).path y

def Correct {n : Nat} (p : Plan n) : Prop :=
  ∀ x y : Year, Matches x y → (p.run y = true ↔ BothRise x y)

private theorem pathBound {n : Nat} (p : Plan n) (y : Year) : (p.path y).length ≤ n := by
  induction p with
  | done => simp [Plan.path]
  | ask i next ih => exact Nat.succ_le_succ (ih (y i))

private theorem pathAgrees {n : Nat} (p : Plan n) (y z : Year)
    (same : ∀ i, i ∈ p.path y → z i = y i) : p.run z = p.run y := by
  induction p with
  | done => rfl
  | ask i next ih =>
    have eq := same i (List.mem_cons_self ..)
    simp only [Plan.run, eq]
    exact ih (y i) (fun j hj => same j (List.mem_cons_of_mem _ hj))

/-- If a plan stops immediately, use a fictitious first question.
    Otherwise f is its actual first question and the path starts with f. -/
private theorem witnessPath {n : Nat} (p : Plan n) (hn : n ≤ 10) :
    ∃ (q : List Month) (f : Month), f ∈ q ∧ q.length ≤ 10 ∧ p.path (oracle f) ⊆ q := by
  cases p with
  | done => exact ⟨[0], 0, by simp, by decide, by simp [Plan.path]⟩
  | ask i next =>
    let p := Plan.ask i next
    exact ⟨p.path (oracle i), i, List.mem_cons_self ..,
      Nat.le_trans (pathBound p (oracle i)) hn, List.Subset.refl _⟩

theorem tenImpossible {n : Nat} (p : Plan n) (hn : n ≤ 10) : ¬ Correct p := by
  intro ok
  obtain ⟨q, f, hf, hq, sub⟩ := witnessPath p hn
  obtain ⟨y, z, my, mz, sy, sz, _, _, no, yes⟩ := adversary q f hf hq
  have eqy := pathAgrees p (oracle f) y (fun i hi => sy i (sub hi))
  have eqz := pathAgrees p (oracle f) z (fun i hi => sz i (sub hi))
  apply no
  apply (ok _ y my).mp
  rw [eqy, ← eqz]
  exact (ok _ z mz).mpr yes

/-- Ask a fixed list, then apply the decision rule to answers padded by zeros. -/
def fixed (q : List Month) (rule : Year → Bool) : Plan q.length :=
  match q with
  | [] => .done (rule (fun _ => 0))
  | i :: tail => .ask i (fun v => fixed tail (fun row => rule (put row i v)))

private theorem runFixed (q : List Month) (rule : Year → Bool) (y : Year) :
    (fixed q rule).run y = rule (fun i => if i ∈ q then y i else 0) := by
  induction q generalizing rule with
  | nil => simp [fixed, Plan.run]
  | cons i tail ih =>
    simp only [fixed, Plan.run, ih]
    apply congrArg rule
    funext j
    by_cases h : j = i <;> simp [put, h]

def firstEleven : List Month := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

def verdict (padded : Year) : Bool :=
  let y := put padded 11 (529019 - annual padded)
  decide (BothRise (remainder y) y)

def eleven : Plan 11 := fixed firstEleven verdict

private theorem runEleven (y : Year) :
    eleven.run y = verdict (fun i => if i ∈ firstEleven then y i else 0) :=
  runFixed firstEleven verdict y

private theorem verdictIff (padded : Year) :
    verdict padded = true ↔
      let y := put padded 11 (529019 - annual padded)
      BothRise (remainder y) y :=
  decide_eq_true_iff

theorem elevenCorrect : Correct eleven := by
  intro x y hm
  have mask : (fun i => if i ∈ firstEleven then y i else 0) = put y 11 0 := by
    have mem : ∀ i : Month, i ∈ firstEleven ↔ i ≠ 11 := by decide
    funext i
    by_cases h : i = 11 <;> simp [mem, put, h]
  have eq : 529019 - annual (put y 11 0) = y 11 := by
    have := balance y 11 0
    have := hm.2.2
    omega
  have restore : put (put y 11 0) 11 (y 11) = y := by
    funext i
    by_cases h : i = 11 <;> simp [put, h]
  have domestic : remainder y = x := by
    funext i
    unfold remainder
    have := hm.1 i
    omega
  rw [runEleven, mask, verdictIff, eq, restore]
  exact Iff.of_eq (congrArg (fun d => BothRise d y) domestic)

theorem optimal :
    Correct eleven ∧ ∀ n : Nat, (∃ p : Plan n, Correct p) → 11 ≤ n := by
  refine ⟨elevenCorrect, ?_⟩
  rintro n ⟨p, ok⟩
  exact Nat.le_of_not_gt fun h => tenImpossible p (by omega) ok

#print axioms adversary
#print axioms tenImpossible
#print axioms elevenCorrect
#print axioms optimal

end Saarland.WorstCase
