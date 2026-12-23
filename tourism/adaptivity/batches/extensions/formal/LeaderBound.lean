import LeaderPeak

/-!
# An arbitrary largest capacity

Fix all capacities except the distinguished one. Each row total can
be shortened independently to the other capacity sum plus the peak
rank's boundary value among those other positions. The inclusive
threshold in that row is reduced by the same amount.
-/
namespace Transfers.Leader

variable {m h k R S a b t : Nat} {j : Fin m} {x c : Row m}
  {E : List (Fin m)} {u v : Int}

/-- c, R and S are the reduced public totals. The full table adds
a units in the first row and b units in the second at column j. -/
structure Shorten (c : Row m) (j : Fin m) (R S h k a b : Nat) : Prop where
  balance : R + S = total c
  first : ∃ t E, Cut c j h t E ∧ (a = 0 ∨ rest c j + t ≤ R)
  second : ∃ t E, Cut c j k t E ∧ (b = 0 ∨ rest c j + t ≤ S)

theorem lifted (hx : Feasible c R x) :
    Feasible (addAt j (a+b) c) (R+a) (addAt j a x) := by
  refine ⟨?_,by rw [total_add,hx.2]⟩
  intro i
  by_cases same : i = j
  · rw [same,here,here]; have := hx.1 j; omega
  rw [away same,away same]
  exact hx.1 i

theorem complement (hx : Feasible c R x) :
    other (addAt j (a+b) c) (addAt j a x) = addAt j b (other c x) := by
  funext i
  by_cases same : i = j
  · subst i
    unfold other
    rw [here,here,here]
    have := hx.1 j
    omega
  unfold other
  rw [away same,away same,away same]

private theorem forced (room : a = 0 ∨ rest c j + t ≤ R)
    (hx : Feasible (addAt j (a+b) c) (R+a) x) : a ≤ x j := by
  have cap (i) (ne : i ≠ j) : x i ≤ c i := by
    have lim := hx.1 i
    rwa [away ne] at lim
  have := tail_le cap
  have := total_rest x j
  have := hx.2
  omega

theorem Shorten.lower (s : Shorten c j R S h k a b)
    (hx : Feasible (addAt j (a+b) c) (R+a) x) :
    Feasible c R (subAt j a x) ∧ addAt j a (subAt j a x) = x := by
  obtain ⟨_,_,_,first⟩ := s.first
  obtain ⟨_,_,_,second⟩ := s.second
  have left := forced first hx
  have hy := other_feasible hx
  rw [total_add,show total c + (a+b) - (R+a) = S+b by have := s.balance; omega,
    Nat.add_comm a b] at hy
  have right := forced second hy
  have eq : addAt j a (subAt j a x) = x := by
    funext i
    by_cases same : i = j
    · rw [same,here]; rw [subAt,ite_eq_left rfl]; omega
    rw [away same]; simp [subAt,same]
  refine ⟨⟨?_,?_⟩,eq⟩
  · intro i
    by_cases same : i = j
    · subst i
      have cap := hx.1 j
      rw [here] at cap
      unfold other at right
      rw [here] at right
      rw [subAt,ite_eq_left rfl]
      omega
    have cap := hx.1 i
    rw [away same] at cap
    simpa [subAt,same] using cap
  have sum := total_add (subAt j a x) j a
  rw [eq,hx.2] at sum
  omega

theorem Shorten.label (s : Shorten c j R S h k a b) (hx : Feasible c R x) (u v : Int) :
    voteN (addAt j (a+b) c) h k (u + ↑a) (v + ↑b) (addAt j a x) = voteN c h k u v x := by
  obtain ⟨t,E,ce,first⟩ := s.first
  obtain ⟨z,W,cw,second⟩ := s.second
  have hy := other_feasible hx
  have left : a = 0 ∨ t ≤ x j := by
    have := tail_le (j := j) (x := x) (c := c) (fun i _ => hx.1 i)
    have := total_rest x j
    have := hx.2
    omega
  have right : b = 0 ∨ z ≤ other c x j := by
    have := tail_le (j := j) (x := other c x) (c := c) (fun i _ => hy.1 i)
    have := total_rest (other c x) j
    have := hy.2
    have := s.balance
    omega
  rw [Bool.eq_iff_iff,voteN_true,voteN_true,PassN,PassN,complement hx]
  exact and_congr (peak_shift ce hx.1 left) (peak_shift cw hy.1 right)

theorem Shorten.optima (s : Shorten c j R S h k a b)
    (u v : Int) (D B F P : Nat) (order : List (Fin m)) :
    let full := addAt j (a+b) c
    let f := voteN full h k (u + ↑a) (v + ↑b)
    let g := voteN c h k u v
    (AdaptiveMinimum full (R+a) f D ↔ AdaptiveMinimum c R g D) ∧
    (TwoBatchMinimum full (R+a) f B ↔ TwoBatchMinimum c R g B) ∧
    (Minimum full (R+a) f F ↔ Minimum c R g F) ∧
    (PrefixMinimum full (R+a) f order P ↔ PrefixMinimum c R g order P) := by
  intro full f g
  let up : Replay full (R+a) f c R g :=
    ⟨fun i n => if i = j then n+a else n,fun _ hx => lifted hx,fun _ hx => s.label hx u v⟩
  apply up.optima
  refine ⟨fun i n => if i = j then n-a else n,fun _ hx => (s.lower hx).1,?_⟩
  intro x hx
  obtain ⟨ok,eq⟩ := s.lower hx
  have same := s.label ok u v
  rw [eq] at same
  exact same.symm

/-- Starting from the larger table, compute the two amounts that can
be removed. The largest remaining positions of each row need only
be bounded through Cut. -/
theorem normalized {p q : Nat} {A B : List (Fin m)}
    (balance : R + S = total c) (left : Cut c j h p A) (right : Cut c j k q B) :
    let T := min R (rest c j + p)
    let U := min S (rest c j + q)
    let C := subAt j ((R-T)+(S-U)) c
    addAt j ((R-T)+(S-U)) C = c ∧
      C j + rest c j = T+U ∧ Shorten C j T U h k (R-T) (S-U) := by
  intro T U C
  have mass := total_rest c j
  have t : T = min R (rest c j + p) := rfl
  have z : U = min S (rest c j + q) := rfl
  have small : (R-T)+(S-U) ≤ c j := by omega
  have atj : C j = c j - ((R-T)+(S-U)) := by simp [C,subAt]
  have off (i) (ne : i ≠ j) : C i = c i := by simp [C,subAt,ne]
  have tail : rest C j = rest c j :=
    Nat.le_antisymm (tail_le (fun i ne => Nat.le_of_eq (off i ne)))
      (tail_le (fun i ne => Nat.le_of_eq (off i ne).symm))
  refine ⟨?_,by omega,?_,?_,?_⟩
  · funext i
    by_cases eq : i = j
    · rw [eq,here,atj]; omega
    rw [away eq,off i eq]
  · rw [total_rest C j,tail]; omega
  · exact ⟨p,A,⟨left.few,fun i ne miss => by rw [off i ne]; exact left.low i ne miss⟩,by omega⟩
  exact ⟨q,B,⟨right.few,fun i ne miss => by rw [off i ne]; exact right.low i ne miss⟩,by omega⟩

#print axioms normalized
#print axioms Shorten.lower
#print axioms Shorten.label
#print axioms Shorten.optima

end Transfers.Leader
