import BatchSharpTests

/-!
# A three-batch plan of cost q+2
-/

namespace Transfers.BatchSharp

variable {m q : Nat} {c x y z : Row m} {A B C E i j k l r : Fin m}
  {G Q : List (Fin m)}

variable {J : Fin m}

private theorem candidates (h : Agree (i :: B :: G.erase J) x y) : Agree (G.erase J) x y :=
  fun k hk => h k (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk))

private theorem same_empty (h : Agree (i :: B :: G.erase J) x y)
    (empty : ∀ k ∈ G.erase J, y k = 0) : ∀ k ∈ G.erase J, x k = 0 :=
  fun k hk => (candidates h k hk).trans (empty k hk)

namespace Family

variable (f : Family c q A B C E G)
include f

private theorem ask_nonzero (nz : x B ≠ 0) :
    DecidesOn c 5 (vote c 4 5) (C :: B :: G.erase J) x J := by
  intro y z hy hz ay az eq
  have same := ay.trans az.symm
  have yb := ay B (by simp)
  have zb := az B (by simp)
  have yc := same C (by simp)
  rw [Bool.eq_iff_iff, f.nonzero_test hy (by omega), f.nonzero_test hz (by omega),
    yb, zb, yc, hit_last (candidates same) eq]

private theorem ask_zero (hj : J ∈ G) (xb : x B = 0) :
    ∃ k, DecidesOn c 5 (vote c 4 5) (A :: B :: G.erase J) x k := by
  have pinned {w : Row m} (a : Agree (A :: B :: G.erase J) w x) :
      w A = x A ∧ w B = 0 := ⟨a A (by simp), (a B (by simp)).trans xb⟩
  by_cases three : x A = 3
  · refine ⟨J, ?_⟩
    intro y z hy hz ay az eq
    obtain ⟨ya,yb⟩ := pinned ay
    obtain ⟨za,zb⟩ := pinned az
    rw [Bool.eq_iff_iff, f.zero_test hy yb, f.zero_test hz zb, ya, za, three,
      hit_last (candidates (ay.trans az.symm)) eq]
    simp
  by_cases four : x A = 4
  · refine ⟨C, ?_⟩
    intro y z hy hz ay az eq
    obtain ⟨ya,yb⟩ := pinned ay
    obtain ⟨za,zb⟩ := pinned az
    rw [Bool.eq_iff_iff, f.zero_test hy yb, f.zero_test hz zb, ya, za, four, eq]
    simp
  by_cases empty : ∀ k ∈ G.erase J, x k = 0
  · refine ⟨E, ?_⟩
    intro y z hy hz ay az eq
    obtain ⟨ya,yb⟩ := pinned ay
    obtain ⟨za,zb⟩ := pinned az
    rw [Bool.eq_iff_iff,
      f.empty_test hy hj yb (by omega) (by omega) (same_empty ay empty),
      f.empty_test hz hj zb (by omega) (by omega) (same_empty az empty), ya, za, eq]
  · refine ⟨C, ?_⟩
    intro y z hy hz ay az eq
    obtain ⟨ya,yb⟩ := pinned ay
    obtain ⟨za,zb⟩ := pinned az
    rw [Bool.eq_iff_iff,
      f.occupied_test hy yb (by omega) (by omega) (fun h => empty (same_empty ay.symm h)),
      f.occupied_test hz zb (by omega) (by omega) (fun h => empty (same_empty az.symm h)),
      ya, za, eq, hit_agree (candidates (ay.trans az.symm))]

/-- Any single candidate J can be left out of the first batch. -/
theorem three_batches (hj : J ∈ G) :
    (B :: G.erase J).length = q ∧ TwoFinalQuestions c 5 (vote c 4 5) (B :: G.erase J) := by
  constructor
  · rw [List.length_cons, List.length_erase_of_mem hj, f.len]
    have := f.one
    omega
  intro x _
  by_cases zero : x B = 0
  · exact ⟨A, fun _ _ same => f.ask_zero hj ((same B List.mem_cons_self).trans zero)⟩
  · refine ⟨C, ?_⟩
    intro y _ same
    exact ⟨J, f.ask_nonzero (fun eq => zero ((same B List.mem_cons_self).symm.trans eq))⟩

theorem upper : AdaptiveAtMost c 5 (vote c 4 5) (q + 2) := by
  obtain ⟨J,hj⟩ := f.nonempty
  obtain ⟨len, plan⟩ := f.three_batches hj
  have bound := plan.adaptive
  rw [len] at bound
  exact bound

end Family

#print axioms Family.three_batches
#print axioms Family.upper

end Transfers.BatchSharp
