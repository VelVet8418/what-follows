import Saarland

/- Complete characterization of disclosure sets for the published replies. -/
namespace Saarland

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

abbrev BothRise (x y : Year) : Prop := ¬ Capped x 443043 ∧ ¬ Capped y 137871

def Certifies (S : Month → Prop) : Prop :=
  ∀ x y : Year, Matches x y → (∀ i, S i → y i = publishedF i) → BothRise x y

def AtMostOneHidden (S : Month → Prop) : Prop :=
  ∀ i j : Month, ¬ S i → ¬ S j → i = j

/-- Two rows with equal totals that agree away from one index agree everywhere. -/
theorem oneOmission {n : Nat} (x y : Fin n → Nat) (a : Fin n)
    (total : (List.ofFn x).sum = (List.ofFn y).sum)
    (same : ∀ i, i ≠ a → x i = y i) : x a = y a := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    simp only [List.ofFn_succ, List.sum_cons] at total
    cases a using Fin.cases with
    | zero =>
      have he : (fun i : Fin n => x i.succ) = (fun i : Fin n => y i.succ) :=
        funext fun i => same i.succ (Fin.succ_ne_zero i)
      rw [he] at total
      exact Nat.add_right_cancel total
    | succ i =>
      rw [same 0 (Ne.symm (Fin.succ_ne_zero i))] at total
      exact ih (fun k => x k.succ) (fun k => y k.succ) i (Nat.add_left_cancel total)
        (fun k hk => same k.succ (fun eq => hk (Fin.succ_inj.mp eq)))

theorem determined {S : Month → Prop} (few : AtMostOneHidden S) (x y : Year)
    (total : annual x = annual y) (same : ∀ i, S i → x i = y i) : x = y := by
  funext i
  by_cases hi : S i
  · exact same i hi
  · apply oneOmission x y i total
    intro j hj
    exact same j (Classical.byContradiction fun hn => hj (few j i hn hi))

/-- A candidate pair controls all distinct pairs if it dominates every outsider. -/
theorem cappedByPair (x : Year) (a b : Month) (cap : Nat)
    (hs : x a + x b ≤ cap)
    (h : ∀ m, m ≠ a → m ≠ b → x m ≤ x a ∧ x m ≤ x b) : Capped x cap := by
  intro i j hij
  by_cases ia : i = a
  · subst i
    by_cases jb : j = b
    · exact jb.symm ▸ hs
    · exact Nat.le_trans (Nat.add_le_add_left (h j (Ne.symm hij) jb).2 _) hs
  by_cases jb : j = b
  · subst j
    exact Nat.le_trans (Nat.add_le_add_right (h i ia hij).1 _) hs
  by_cases ib : i = b
  · subst i
    by_cases ja : j = a
    · rw [ja, Nat.add_comm]
      exact hs
    · have := (h j ja jb).1
      omega
  have := (h i ia ib).2
  by_cases ja : j = a
  · rw [ja]
    omega
  · have := (h j ja jb).1
    omega

/-- The two finite checks verify margins, peak sums and domination, for all
    recipients outside the corresponding peak pair. -/
private theorem domesticEdit : ∀ a b : Month,
    (a = june ∨ a = august) → b ≠ june → b ≠ august →
    let f := move a b 7714
    let d := remainder f
    Matches d f ∧ d june + d august = 443043 ∧
      (∀ m, m ≠ june → m ≠ august → d m ≤ d june ∧ d m ≤ d august) := by
  decide

private theorem foreignEdit : ∀ a b : Month,
    (a = july ∨ a = august) → b ≠ july → b ≠ august →
    let f := move b a 11650
    Matches (remainder f) f ∧ f july + f august = 137871 ∧
      (∀ m, m ≠ july → m ≠ august → f m ≤ f july ∧ f m ≤ f august) := by
  decide

private abbrev Crosses (a b : Month) : Prop :=
  ((a = june ∨ a = august) ∧ b ≠ june ∧ b ≠ august) ∨
  ((a = july ∨ a = august) ∧ b ≠ july ∧ b ≠ august)

private theorem separates : ∀ a b : Month,
    (a = june ∨ a = july ∨ a = august) → a ≠ b → Crosses a b ∨ Crosses b a := by
  decide

private theorem hiddenTransfer {S : Month → Prop} {a b : Month}
    (ha : ¬ S a) (hb : ¬ S b) (cross : Crosses a b) :
    ∃ x y : Year, Matches x y ∧ (∀ i, S i → y i = publishedF i) ∧
      (Capped x 443043 ∨ Capped y 137871) := by
  have unseen (i : Month) (hi : S i) : i ≠ a ∧ i ≠ b :=
    ⟨fun e => ha (e ▸ hi), fun e => hb (e ▸ hi)⟩
  rcases cross with ⟨h, h₁, h₂⟩ | ⟨h, h₁, h₂⟩
  · obtain ⟨hm, hs, hd⟩ := domesticEdit a b h h₁ h₂
    refine ⟨_, _, hm, ?_, .inl (cappedByPair _ june august _ (Nat.le_of_eq hs) hd)⟩
    intro i hi
    simp [move, (unseen i hi).1, (unseen i hi).2]
  · obtain ⟨hm, hs, hf⟩ := foreignEdit a b h h₁ h₂
    refine ⟨_, _, hm, ?_, .inr (cappedByPair _ july august _ (Nat.le_of_eq hs) hf)⟩
    intro i hi
    simp [move, (unseen i hi).1, (unseen i hi).2]

theorem hiddenCounterexample {S : Month → Prop}
    (miss : ¬ (S june ∧ S july ∧ S august)) (many : ¬ AtMostOneHidden S) :
    ∃ x y : Year, Matches x y ∧ (∀ i, S i → y i = publishedF i) ∧
      (Capped x 443043 ∨ Capped y 137871) := by
  classical
  have summer : ∃ a, (a = june ∨ a = july ∨ a = august) ∧ ¬ S a := by
    by_cases hj : S june
    · by_cases hk : S july
      · exact ⟨august, .inr (.inr rfl), fun h => miss ⟨hj, hk, h⟩⟩
      · exact ⟨july, .inr (.inl rfl), hk⟩
    · exact ⟨june, .inl rfl, hj⟩
  obtain ⟨a, sa, ha⟩ := summer
  have spare : ∃ b, ¬ S b ∧ a ≠ b := by
    apply Classical.byContradiction
    intro none
    have eq (i) (hi : ¬ S i) : a = i :=
      Classical.byContradiction fun h => none ⟨i, hi, h⟩
    exact many fun i j hi hj => (eq i hi).symm.trans (eq j hj)
  obtain ⟨b, hb, hab⟩ := spare
  rcases separates a b sa hab with h | h
  · exact hiddenTransfer ha hb h
  · exact hiddenTransfer hb ha h

/-- All subsets, with no bound on the number of disclosed months. -/
theorem certifies_iff (S : Month → Prop) :
    Certifies S ↔ (S june ∧ S july ∧ S august) ∨ AtMostOneHidden S := by
  constructor
  · intro cert
    by_cases allThree : S june ∧ S july ∧ S august
    · exact .inl allThree
    right
    apply Classical.byContradiction
    intro many
    obtain ⟨x, y, hm, same, safe⟩ := hiddenCounterexample allThree many
    exact safe.elim (cert x y hm same).1 (cert x y hm same).2
  · intro suff x y hm same
    rcases suff with ⟨hj, hk, ha⟩ | few
    · exact threeEnough x y hm (same _ hj) (same _ hk) (same _ ha)
    · have eq := determined few y publishedF (hm.2.2.trans actual.1.2.2.symm) same
      exact threeEnough x y hm (congrFun eq june) (congrFun eq july) (congrFun eq august)

#print axioms oneOmission
#print axioms determined
#print axioms cappedByPair
#print axioms hiddenCounterexample
#print axioms certifies_iff

end Saarland
