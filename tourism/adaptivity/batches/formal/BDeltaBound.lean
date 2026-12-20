import BDeltaLayout

/-!
# The excess-mass contradiction

If J exceeds K, the timed schedule gives two opposite completions
through every history of cost at most d. The normalized witness and
the two uniqueness statements supply the rigidity needed by the
failure criterion.
-/

namespace Transfers.Batch.Delta

variable {m : Nat} {c : Row m} {R d A t : Nat} {u v : Int}
  {p a b h : Fin m} {E L : List (Fin m)} {g : Schedule m} {D : List Nat}

theorem Plan.ambiguous (plan : Plan c R u v E p L a b h A t g D)
    (s : Setup c R d u v E p L) (n : Normal c R u v E p L a b h A t)
    (kle : K c v b h ≤ t) (rigid : Rigid c R u v E p L a b h A t) :
    g.Ambiguous c R d (vote c u v) := by
  intro P C Q x hist short
  obtain ⟨φ, i, j, legal, pair, first, vals, off⟩ := hist.plan
  rw [plan.b_eq, plan.h_eq] at pair
  obtain ⟨F, f, w, last⟩ := reserve hist legal vals
  obtain ⟨e, r⟩ := plan.ready s n kle pair off last
  apply r.opposite s n rigid
  have ne (k) (hk : k ∈ E) := separated s (List.mem_cons_of_mem p hk) plan.tail
  have distinct : [a, g.pivot, i, j].Nodup := by
    rcases pair with ⟨ib, jh⟩ | ⟨ih, jb⟩
    · simp [ib, jh, n.ab, n.ah, n.bh, ne a n.ha, (ne b n.hb).symm, (ne h n.hh).symm]
    · simp [ih, jb, n.ab, n.ah, n.bh.symm, ne a n.ha, (ne b n.hb).symm, (ne h n.hh).symm]
  have tail : g.pivot ∉ g.pool := fun e =>
    separated s (plan.member s n e).1 plan.tail rfl
  have zero : j ∉ g.pool := by
    intro hj
    obtain ⟨_, jb, jh, _⟩ := plan.member s n hj
    exact r.side.elim jb jh
  have lengths := hist.loc.length_eq
  rw [List.length_append] at lengths
  obtain ⟨extra, mobile⟩ := plan.size s n
  exact choices hist last first distinct (plan.fixed s n) tail zero
    (by omega) (fun h => by have := mobile h; omega)

/-- Only the second-row pair at the original failing endpoint and
the forced identity of a strictly larger companion are needed from
normalization. -/
theorem j_le_k_of (s : Setup c R d u v E p L) (n : Normal c R u v E p L a b h A t)
    (kle : K c v b h ≤ t)
    (normalize : ∀ {z w : Row m} {j r : Fin m},
      Boundary p L p j → Jump c R u E z p j r → Feasible c R w → Transfer j p z w →
        Pass c u v w → ∃ r' i k,
          Normal c R u v E p L r' i k (max (z r) (z p)) (min (z r) (z p)) ∧
          v < (↑(other c z i + other c z k) : Int) ∧
          (r ∈ E → r ≠ i → r ≠ k → r' = r) ∧ (r ∈ E → z p < z r → r' = r))
    (fixed : ∀ {i k}, Normal c R u v E p L a i k A t → SamePair b h i k)
    (mobile : ∀ {r i k}, Normal c R u v E p L r i k A t → A ≤ t + 1 → SamePair b h i k) :
    J R u ≤ K c v b h := by
  have rigid : Rigid c R u v E p L a b h A t := by
    intro z w r j hr jl pinned jump zp zr hw tr pass
    obtain ⟨r', i, k, n', big, _, force⟩ := normalize (.inl ⟨rfl, jl⟩) jump hw tr pass
    rw [zr, zp, Nat.max_eq_left n.order, Nat.min_eq_right n.order] at n'
    have pair : SamePair b h i k := by
      by_cases large : t + 1 < A
      · have eq := force hr (by rw [zp, zr]; omega)
        rw [eq, pinned large] at n'
        exact fixed n'
      exact mobile n' (by omega)
    rcases pair with ⟨ib, kh⟩ | ⟨ih, kb⟩
    · rw [ib, kh] at big
      exact big
    · rw [ih, kb, Nat.add_comm] at big
      exact big
  apply Nat.le_of_not_lt
  intro excess
  obtain ⟨g, D, plan⟩ := prepare s n excess
  exact Schedule.obstruction s.ok (plan.ambiguous s n kle rigid)

#print axioms Plan.ambiguous
#print axioms j_le_k_of

end Transfers.Batch.Delta
