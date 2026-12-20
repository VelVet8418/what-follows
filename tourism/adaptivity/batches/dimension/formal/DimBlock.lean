import DimSlots

/-!
# Online choice of the raised position

When both final positions can take the high value, it may be reserved
for the last question. Otherwise an original endpoint still in the pair
takes priority for its own role.
-/

namespace Transfers.Dimension

variable {m : Nat} {B T Q A C : List (Fin m)} {L : List Nat}
variable {r z c x : Row m} {a b i j : Fin m} {t v : Nat}
variable {hold : Bool}

def raised (i j : Fin m) (hold : Bool) (T : List (Fin m)) (first : Bool) (a : Fin m) : Bool :=
  if hold then !first
  else if i ∉ T then decide (a = i)
  else if j ∉ T then decide (a ≠ j) else first

def pairRule (B : List (Fin m)) (L : List Nat) (i j : Fin m) (t v : Nat)
    (hold : Bool) (outer : Rule m) : Rule m := fun A a =>
  if a ∈ B then
    if (seen B A).length < L.length then offer B L A
    else if raised i j hold ((seen B A).take L.length)
        (decide ((seen B A).length = L.length)) a then t else v
  else outer A a

namespace Slots

variable (sl : Slots B Q L z r a b T)
include sl

theorem choose_roles (hi : i ∈ B) (hj : j ∈ B) (ij : i ≠ j)
    (room : t ≤ c i)
    (big : ∀ w ∈ B, w ≠ i → w ≠ j → t ≤ c w ∧ c j ≤ c w)
    (flex : hold = true → ∀ w ∈ B, t ≤ c w ∧ c j ≤ c w) :
    (raised i j hold T true a = true ∧ raised i j hold T false b = false ∧
      t ≤ c a ∧ c j ≤ c b ∧ hold = false) ∨
    (raised i j hold T true a = false ∧ raised i j hold T false b = true ∧
      t ≤ c b ∧ c j ≤ c a) := by
  have first (w) (hw : w ∈ B) (miss : w ≠ j) : t ≤ c w := by
    by_cases wi : w = i
    · exact wi ▸ room
    exact (big w hw wi miss).1
  have last (w) (hw : w ∈ B) (miss : w ≠ i) : c j ≤ c w := by
    by_cases wj : w = j
    · exact Nat.le_of_eq (congrArg c wj.symm)
    exact (big w hw miss wj).2
  cases hold with
  | true =>
    exact .inr ⟨rfl,rfl,(flex rfl b sl.second).1,(flex rfl a sl.first).2⟩
  | false =>
    by_cases it : i ∈ T
    · have ni : a ≠ i ∧ b ≠ i := by
        have nd := sl.nodup
        simp only [List.nodup_cons,List.mem_cons,not_or] at nd
        exact ⟨fun e => nd.1.2 (e ▸ it),fun e => nd.2.1 (e ▸ it)⟩
      by_cases jt : j ∈ T
      · have aj : a ≠ j := fun e => (List.nodup_cons.mp sl.nodup).1
          (List.mem_cons_of_mem _ (e ▸ jt))
        exact .inl ⟨by simp [raised,it,jt],by simp [raised,it,jt],
          first a sl.first aj,last b sl.second ni.2,rfl⟩
      by_cases aj : a = j
      · have bj : b ≠ j := fun e => sl.distinct (aj.trans e.symm)
        exact .inr ⟨by simp [raised,it,jt,aj],by simp [raised,it,jt,bj],
          first b sl.second bj,last a sl.first ni.1⟩
      have bj : b = j := Decidable.byContradiction fun h => jt (sl.rest hj (Ne.symm aj) (Ne.symm h))
      exact .inl ⟨by simp [raised,it,jt,aj],by simp [raised,it,jt,bj],
        first a sl.first aj,last b sl.second ni.2,rfl⟩
    by_cases ai : a = i
    · have bi : b ≠ i := fun e => sl.distinct (ai.trans e.symm)
      exact .inl ⟨by simp [raised,it,ai],by simp [raised,it,bi], first a sl.first
        (fun h => ij (ai.symm.trans h)),last b sl.second bi,rfl⟩
    have bi : b = i := Decidable.byContradiction fun h => it (sl.rest hi (Ne.symm ai) (Ne.symm h))
    exact .inr ⟨by simp [raised,it,ai], by simp [raised,it,bi],
      first b sl.second (fun h => ij (bi.symm.trans h)),last a sl.first ai⟩

theorem follows_pair (outer : Rule m)
    (xa : x a = if raised i j hold T true a then t else v)
    (xb : x b = if raised i j hold T false b then t else v)
    (fixed : ∀ w ∈ T, x w = r w)
    (outside : ∀ A k C, Q = A ++ k :: C → k ∉ B → x k = outer A k) :
    Follows (pairRule B L i j t v hold outer) Q x := by
  intro A k C e
  have len : T.length = L.length := by simpa using congrArg List.length sl.vals
  unfold pairRule
  by_cases kb : k ∈ B
  · rw [ite_eq_left kb]
    by_cases ka : k = a
    · subst k
      rw [sl.at_first e]
      simp [← len,xa]
    by_cases kb' : k = b
    · subst k
      rw [sl.at_last e]
      simp [← len,xb]
      omega
    have kt := sl.rest kb ka kb'
    obtain ⟨short, val⟩ := sl.early e kt
    rw [ite_eq_left short, fixed k kt, val]
  rw [ite_eq_right kb]
  exact outside A k C e kb

end Slots

end Transfers.Dimension
