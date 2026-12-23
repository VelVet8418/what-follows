import DisjointSupport

/-!
# The two positive replies used by the support test

After questions i and j, either leave one unit, or leave at least two.
In the second case the answer at j is the same for every possible
nonunit third position. No third position is chosen in advance.
-/
namespace Transfers.DisjointSupport

open Gap

variable {m R k : Nat} {c x : Row m} {v : Int}
variable {i j l : Fin m} {b w : Nat}

abbrev Candidate (c : Row m) (R k : Nat) (v : Int) (i j l : Fin m) :=
  Admissible c R 3 k v [i,j,l]

/-- Filling i and j leaves a positive amount that fits at any candidate. -/
theorem reserve (sep : Separated c R 3 k v) (ok : Candidate c R k v i j l) :
    c i + c j < R ∧ c i + c l < R ∧ c j + c l < R ∧ R ≤ c i + c j + c l := by
  obtain ⟨a,b,d⟩ : i ≠ j ∧ i ≠ l ∧ j ≠ l := by simpa [and_assoc] using ok.nd
  have ij := ok.small sep (A := [i,j]) (by simp [a]) (by simp) (by simp)
  have il := ok.small sep (A := [i,l]) (by simp [b]) (by simp) (by simp)
  have jl := ok.small sep (A := [j,l]) (by simp [d]) (by simp) (by simp)
  have := ok.room
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at *
  omega

def Reply (c : Row m) (R k : Nat) (v : Int) (i j l : Fin m) (b w : Nat) : Prop :=
  ∃ x, Feasible c R x ∧ voteN c 3 k (↑R - 1) v x = true ∧
    x i = c i ∧ x j = b ∧ x l = w ∧ (∀ z, z ∉ [i,j,l] → x z = 0)

theorem fill (ok : Candidate c R k v i j l) (hj : b ≤ c j) (hl : w ≤ c l)
    (mass : c i + b + w = R) : Reply c R k v i j l b w := by
  obtain ⟨a,e,d⟩ : i ≠ j ∧ i ≠ l ∧ j ≠ l := by simpa [and_assoc] using ok.nd
  let y : Row m := fun z => if z = i then c i else if z = j then b else if z = l then w else 0
  have yi : y i = c i := by simp [y]
  have yj : y j = b := by simp [y,a.symm]
  have yl : y l = w := by simp [y,e.symm,d.symm]
  have off (z) (miss : z ∉ [i,j,l]) : y z = 0 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at miss
    simp [y,miss.1,miss.2.1,miss.2.2]
  have hy : Feasible c R y := by
    constructor
    · intro z
      by_cases h : z ∈ [i,j,l]
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl | rfl
        · exact Nat.le_of_eq yi
        · exact yj.symm ▸ hj
        · exact yl.symm ▸ hl
      rw [off z h]; exact Nat.zero_le _
    rw [Batch.total_supported ok.nd off]
    simpa [yi,yj,yl,Nat.add_assoc] using mass
  exact ⟨y,hy,ok.yes hy off,yi,yj,yl,off⟩

theorem full_reply (sep : Separated c R 3 k v) (ok : Candidate c R k v i j l) :
    0 < R - (c i + c j) ∧ Reply c R k v i j l (c j) (R - (c i + c j)) := by
  obtain ⟨_,_,_,_⟩ := reserve sep ok
  exact ⟨by omega,fill ok (Nat.le_refl _) (by omega) (by omega)⟩

/-- On every candidate with at least two places, the same reply leaves
the same mass to find. Both depend only on the first two positions. -/
theorem heavy_reply (sep : Separated c R 3 k v) (ok : Candidate c R k v i j l)
    (big : 2 ≤ c l) :
    let w := max 2 (R - (c i + c j))
    0 < R - c i - w ∧ Reply c R k v i j l (R - c i - w) w := by
  obtain ⟨_,_,_,_⟩ := reserve sep ok
  dsimp only
  exact ⟨by omega,fill ok (by omega) (by omega) (by omega)⟩

#print axioms reserve
#print axioms full_reply
#print axioms heavy_reply

end Transfers.DisjointSupport
