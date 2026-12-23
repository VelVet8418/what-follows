import FourChoice

/-!
# From a numerical conflict to a pair of actual completions

Both completions agree at the root and at d. Capacities u,v are hidden.
The integers i,j are the passing values at u,v and k,l are failing values.
-/
namespace Transfers.Rounds.Four
variable {d u v z w r L K p i j k l : Nat}

structure Clash (d u v z w r L K p i j k l : Nat) : Prop where
  fits : p ≤ d ∧ i ≤ u ∧ j ≤ v ∧ k ≤ u ∧ l ≤ v
  totals : p+i+j = r ∧ p+k+l = r
  first : z ≤ L ∨ p ≤ L ∨ i ≤ L ∨ j ≤ L
  second : w ≤ K ∨ d ≤ p+K ∨ u ≤ i+K ∨ v ≤ j+K
  fails : L < z ∧ L < p ∧ L < k ∧ L < l

theorem Clash.swap (pair : Clash d u v z w r L K p i j k l) :
    Clash d v u z w r L K p j i l k := by
  obtain ⟨_,_,_,_,_⟩ := pair
  constructor <;> omega

theorem Clash.cross (pair : Clash d u v z w r L K p i j k l) :
    Cross d u v z w r L K := by
  obtain ⟨_,_,_,_,_⟩ := pair
  unfold Cross Hit
  by_cases low : i ≤ L
  · left
    omega
  right
  omega

private theorem realize {t : Nat} (high : L < z) (cap : L < u)
    (fit : L < r-t ∧ r-t ≤ d ∧ t ≤ r)
    (range : 2*L+2 ≤ t ∧ t ≤ L+v)
    (other : w ≤ K ∨ u ≤ L+K ∨ d ≤ r-t+K ∨ v ≤ t+K) :
    ∃ p i j k l, Clash d u v z w r L K p i j k l := by
  by_cases small : w ≤ K ∨ u ≤ L+K ∨ d ≤ r-t+K
  · refine ⟨r-t,L,t-L,L+1,t-(L+1),?_⟩
    constructor <;> omega
  refine ⟨r-t,t-v,min t v,L+1,t-(L+1),?_⟩
  constructor <;> omega

theorem Hit.clash (hit : Hit d u v z w r L K) :
    ∃ p i j k l, Clash d u v z w r L K p i j k l := by
  obtain ⟨high,cap,room,wide,lo,hi,alt⟩ := hit
  by_cases early : w ≤ K ∨ u ≤ L+K ∨ d+2*L+2 ≤ r+K
  · exact realize (t := max (2*L+2) (r-d)) high room (by omega) (by omega) (by omega)
  exact realize (t := min (L+v) (r-(L+1))) high room (by omega) (by omega) (by omega)

theorem Cross.clash (bad : Cross d u v z w r L K) :
    ∃ p i j k l, Clash d u v z w r L K p i j k l := by
  cases bad with
  | inl h => exact h.clash
  | inr h =>
    obtain ⟨_,_,_,_,_,pair⟩ := h.clash
    exact ⟨_,_,_,_,_,pair.swap⟩

#print axioms Cross.clash
#print axioms Clash.cross
end Transfers.Rounds.Four
