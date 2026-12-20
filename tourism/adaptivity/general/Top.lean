import Peaks

/-!
# Two peak lengths

A first row passes when some list of h distinct coordinates exceeds its
integer cap. The second row may use a different length k and a different
set of coordinates. Both witnesses are tested on the same table.
-/

namespace Transfers

variable {m : Nat}

def AboveN (x : Row m) (h : Nat) (u : Int) : Prop :=
  ∃ W : List (Fin m), W.Nodup ∧ W.length = h ∧ u < (↑(W.map x).sum : Int)

def PassN (c : Row m) (h k : Nat) (u v : Int) (x : Row m) : Prop :=
  AboveN x h u ∧ AboveN (other c x) k v

noncomputable def voteN (c : Row m) (h k : Nat) (u v : Int) (x : Row m) : Bool := by
  classical
  exact decide (PassN c h k u v x)

@[simp] theorem voteN_true {c x : Row m} {h k : Nat} {u v : Int} :
    voteN c h k u v x = true ↔ PassN c h k u v x := by
  simp [voteN]

/-- The two transfer endpoints are next in order after E. -/
structure Frame (c : Row m) (h k d : Nat) (E : List (Fin m)) (i j : Fin m) : Prop where
  hx : 2 ≤ h
  hy : 2 ≤ k
  nd : E.Nodup
  target : d + max h k ≤ E.length
  mi : i ∉ E
  mj : j ∉ E
  ij : i ≠ j
  dom : ∀ t ∈ E, c i ≤ c t ∧ c j ≤ c t
  tail : ∀ t, t ∉ E → t ≠ i → t ≠ j → c t ≤ c i ∧ c t ≤ c j

/-- At z the selected h entries i :: A attain the cap. Their minimum
    s separates them from all outside entries. The donor is j. -/
structure Cross (c z : Row m) (h : Nat) (u : Int) (i j : Fin m)
    (A : List (Fin m)) (s : Nat) : Prop where
  nd : A.Nodup
  len : A.length + 1 = h
  mi : i ∉ A
  mj : j ∉ A
  pos : 0 < z j
  room : z i + 1 ≤ c i
  cap : (↑(z i + (A.map z).sum) : Int) = u
  att : s ∈ (i :: A).map z
  low : s ≤ z i
  high : ∀ a ∈ A, s ≤ z a
  small : ∀ t, t ≠ i → t ∉ A → z t ≤ s

/-- The common data after naming the failing row first. -/
structure Stage (c z : Row m) (R h k d : Nat) (u v : Int)
    (E : List (Fin m)) (i j : Fin m) (A : List (Fin m)) (s : Nat) : Prop where
  ok : AdaptiveAtMost c R (voteN c h k u v) d
  hz : Feasible c R z
  frame : Frame c h k d E i j
  jump : Cross c z h u i j A s

/-- The second row already passes at z and still passes after the transfer to w.
    Two witnesses Y and Z share every member of Y other than possibly i. -/
structure Prior (c z w : Row m) (k : Nat) (v : Int) (E A : List (Fin m))
    (i j : Fin m) (Y Z : List (Fin m)) : Prop where
  nd : Y.Nodup
  len : Y.length = k
  pass : v < (↑(Y.map (other c z)).sum : Int)
  nd' : Z.Nodup
  len' : Z.length = k
  pass' : v < (↑(Z.map (other c w)).sum : Int)
  keep : ∀ t ∈ Y, t ≠ i → t ∈ Z
  subset : ∀ t ∈ Z, t ≠ j → t ∈ Y
  forced : i ∈ Y → E ⊆ A ++ Y

/-- Specializing to two positions agrees exactly with the direct pair test. -/
theorem above_two_iff (x : Row m) (u : Int) : AboveN x 2 u ↔ Above x u := by
  constructor
  · rintro ⟨W, nd, len, gt⟩
    obtain ⟨i, T, rfl⟩ := List.exists_cons_of_ne_nil
      (show W ≠ [] by intro e; simp [e] at len)
    rw [List.length_cons] at len
    obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp (show T.length = 1 by omega)
    exact ⟨i, j, by simpa using nd, by simpa using gt⟩
  · rintro ⟨i, j, ne, gt⟩
    exact ⟨[i, j], by simp [ne], rfl, by simpa using gt⟩

theorem voteN_two (c : Row m) (u v : Int) : voteN c 2 2 u v = vote c u v := by
  funext x
  rw [Bool.eq_iff_iff, voteN_true, vote_true, PassN, Pass, above_two_iff, above_two_iff]

#print axioms voteN_two

end Transfers
