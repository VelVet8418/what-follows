import Init

/-!
# A four-position branch in arithmetic coordinates

The root responses are z and w. The two residual totals are r and s.
The permitted omitted entries are L and K. If we also query capacity d,
a Hit fixes that reply and gives a passing completion and one failing
the first test. The passing completion has its small entry at u.
-/
namespace Transfers.Rounds.Four
variable {a b c d u v z w r s L K : Nat}

def Hit (d u v z w r L K : Nat) : Prop :=
  L < z ∧ L < d ∧ L < u ∧ L+2 ≤ v ∧ 3*L+3 ≤ r ∧ r ≤ L+v+d ∧
    (w ≤ K ∨ u ≤ L+K ∨ d+2*L+2 ≤ r+K ∨ v+L+1 ≤ r+K)

def Cross (d u v z w r L K : Nat) : Prop :=
  Hit d u v z w r L K ∨ Hit d v u z w r L K

def Bad (d u v z w r s L K : Nat) : Prop :=
  Cross d u v z w r L K ∨ Cross d u v w z s K L

theorem Bad.flip (h : Bad d u v z w r s L K) : Bad d u v w z s r K L := h.symm

def Odd (a b c z w r s L K : Nat) : Prop :=
  a = 1 ∧ 2 ≤ b ∧ c = b+1 ∧ L = 0 ∧ K = 0 ∧ r = c ∧ s = c ∧ 0 < z ∧ 0 < w

theorem Odd.flip (h : Odd a b c z w r s L K) : Odd a b c w z s r K L := by
  unfold Odd at *
  omega

/-- With two tied minima, any conflict at the largest yields a conflict
    at each minimum. -/
theorem tie_hit (le : a ≤ c) (hit : Hit c a a z w r L K) :
    Cross a a c z w r L K := by
  unfold Hit at hit
  by_cases large : L+2*a < r
  · left
    unfold Hit
    omega
  right
  unfold Hit
  omega

theorem tie (le : a ≤ c) (bad : Bad c a a z w r s L K) : Bad a a c z w r s L K := by
  rcases bad with (h|h)|(h|h)
  · exact .inl (tie_hit le h)
  · exact .inl (tie_hit le h)
  · exact .inr (tie_hit le h)
  exact .inr (tie_hit le h)

private theorem enough (small : L+2 ≤ a) (ab : a ≤ b) (ac : a ≤ c)
    (low : L < z) (lo : 3*L+3 ≤ r) (hi : r ≤ L+b+c)
    (fit : a+L+1 ≤ r+K) : Cross b a c z w r L K := by
  by_cases high : L+a+b < r
  · left
    unfold Hit
    omega
  right
  unfold Hit
  omega

theorem pivot_first (ab : a < b) (bc : b ≤ c) (mass : r+s = a+b+c)
    (bad : Cross a b c z w r L K) :
    Bad c a b z w r s L K ∧ (Bad b a c z w r s L K ∨ Odd a b c z w r s L K) := by
  have base : L < z ∧ L < a ∧ 3*L+3 ≤ r ∧ r ≤ L+a+c ∧
      (w ≤ K ∨ a ≤ L+K ∨ a+L+1 ≤ r+K) := by
    unfold Cross Hit at bad
    omega
  obtain ⟨low,sm,lo,hi,alt⟩ := base
  by_cases quick : w ≤ K ∨ a ≤ L+K
  · refine ⟨.inl (.inl ?_),.inl (.inl (.inl ?_))⟩ <;> unfold Hit <;> omega
  by_cases small : L+2 ≤ a
  · have fit : a+L+1 ≤ r+K := by omega
    exact ⟨.inl (enough small (by omega) (by omega) low lo (by omega) fit),
      .inl (.inl (enough small (by omega) (by omega) low lo (by omega) fit))⟩
  have one : a = L+1 ∧ K = 0 ∧ 0 < w := by omega
  by_cases large : c+L+1 ≤ r
  · refine ⟨.inl (.inl ?_),.inl (.inl (.inl ?_))⟩ <;> unfold Hit <;> omega
  refine ⟨.inr (.inl ?_),?_⟩
  · unfold Hit
    omega
  by_cases good : b+2 ≤ s+L ∨ c+1 ≤ s+L
  · exact .inl (.inr (.inl (by unfold Hit; omega)))
  by_cases last : b+2 ≤ r
  · exact .inl (.inl (.inl (by unfold Hit; omega)))
  right
  unfold Odd
  omega

theorem pivot (ab : a < b) (bc : b ≤ c) (mass : r+s = a+b+c)
    (bad : Bad a b c z w r s L K) :
    Bad c a b z w r s L K ∧ (Bad b a c z w r s L K ∨ Odd a b c z w r s L K) := by
  cases bad with
  | inl h => exact pivot_first ab bc mass h
  | inr h =>
    obtain ⟨u,t⟩ := pivot_first ab bc (show s+r = a+b+c by omega) h
    exact ⟨u.flip,t.imp Bad.flip Odd.flip⟩

#print axioms pivot
end Transfers.Rounds.Four
