import FourSignal

/-!
# Fix the second query across the answers to the first

Apart from the hidden triple (1,b,b+1) with zero slack in both
tests, the second query has a canonical choice. The exceptional mixed
branch forces the original capacities and totals.
-/
namespace Transfers.Rounds.Four
variable {a b c p R z w r s L K : Nat}

def Block (a b c z w r s L K : Nat) :=
  Bad a b c z w r s L K ∧ Bad b a c z w r s L K ∧ Bad c a b z w r s L K

def Free (p a b c R L K : Nat) :=
  ∀ z w r s, z+w = p → z+r = R → r+s = a+b+c → ¬ Block a b c z w r s L K

def Works (p d u v R L K : Nat) :=
  ∀ z w r s, z+w = p → z+r = R → r+s = d+u+v → ¬ Bad d u v z w r s L K

theorem Block.flip (h : Block a b c z w r s L K) : Block a b c w z s r K L :=
  ⟨h.1.flip,h.2.1.flip,h.2.2.flip⟩

theorem near (ge : 2 ≤ b) (pos : 0 < z) (side : 0 < w ∨ 3 ≤ b) :
    Block 1 b (b+1) z w b (b+2) 0 0 := by
  by_cases live : 0 < w
  · refine ⟨.inr (.inl ?_),.inr (.inl ?_),.inr (.inl ?_)⟩ <;> unfold Hit <;> omega
  refine ⟨.inl (.inl ?_),.inl (.inl ?_),.inl (.inl ?_)⟩ <;> unfold Hit <;> omega

theorem Odd.force (odd : Odd a b c z w r s L K) (budget : Free p a b c R L K)
    (sum : z+w = p) (total : z+r = R) :
    p = 2 ∧ a = 1 ∧ b = 2 ∧ c = 3 ∧ R = 4 ∧ L = 0 ∧ K = 0 := by
  obtain ⟨rfl,ge,rfl,rfl,rfl,rfl,rfl,hz,hw⟩ := odd
  have first : ¬(0 < w-1 ∨ 3 ≤ b) := by
    intro h
    exact budget (z+1) (w-1) b (b+2) (by omega) (by omega) (by omega)
      (near ge (by omega) h)
  have second : ¬(0 < z-1 ∨ 3 ≤ b) := by
    intro h
    exact budget (z-1) (w+1) (b+2) b (by omega) (by omega) (by omega)
      (near ge (by omega) h).flip
  omega

theorem distinct (ab : a < b) (bc : b ≤ c) (budget : Free p a b c R L K) :
    Works p a b c R L K ∨ Works p b a c R L K := by
  by_cases good : Works p a b c R L K
  · exact .inl good
  right
  have exists' : ∃ z w r s, z+w = p ∧ z+r = R ∧ r+s = a+b+c ∧ Bad a b c z w r s L K := by
    apply Classical.byContradiction
    exact fun no => good fun _ _ _ _ h1 h2 h3 fail => no ⟨_,_,_,_,h1,h2,h3,fail⟩
  obtain ⟨z,w,r,s,sum,total,mass,bad⟩ := exists'
  obtain ⟨last,mid⟩ := pivot ab bc mass bad
  have easy : ¬ Bad b a c z w r s L K := fun h => budget _ _ _ _ sum total mass ⟨bad,h,last⟩
  have odd := mid.resolve_left easy
  have force := odd.force budget sum total
  unfold Odd at odd
  intro x y t u h1 h2 h3 fail
  by_cases eq : x = z
  · have e2 : y = w := by omega
    have e3 : t = r := by omega
    have e4 : u = s := by omega
    subst x y t u
    exact easy fail
  unfold Bad Cross Hit at fail
  omega

theorem choice (ab : a ≤ b) (bc : b ≤ c) (budget : Free p a b c R L K) :
    Works p a b c R L K ∨ Works p b a c R L K ∨ Works p c a b R L K := by
  rcases Nat.eq_or_lt_of_le ab with eq|lt
  · subst b
    right
    right
    intro z w r s h1 h2 h3 bad
    have both := tie bc bad
    exact budget z w r s h1 h2 (by omega) ⟨both,both,bad⟩
  exact (distinct lt bc budget).imp_right Or.inl

#print axioms choice
end Transfers.Rounds.Four
