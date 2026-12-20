import Top

/-!
# Counting the three parts of the prefix

The two witness sets can overlap. In E, G lies outside both, U belongs
only to A, and W belongs only to H. Intersections are never counted twice.
-/

namespace Transfers

variable {m : Nat}

structure Parts (E A H G U W : List (Fin m)) : Prop where
  ng : G.Nodup
  nu : U.Nodup
  nw : W.Nodup
  g : ∀ t, t ∈ G ↔ t ∈ E ∧ t ∉ A ∧ t ∉ H
  u : ∀ t, t ∈ U ↔ t ∈ E ∧ t ∈ A ∧ t ∉ H
  w : ∀ t, t ∈ W ↔ t ∈ E ∧ t ∉ A ∧ t ∈ H

variable {E A H G U W : List (Fin m)} {c : Row m} {i j : Fin m} {h k d : Nat}

theorem parts_exists (nd : E.Nodup) (A H : List (Fin m)) :
    ∃ G U W, Parts E A H G U W := by
  let group (p : Fin m → Bool) := E.filter p
  have nodup (p) : (group p).Nodup := List.filter_sublist.nodup nd
  exact ⟨_, _, _,
    nodup (fun t => decide (t ∉ A ∧ t ∉ H)),
    nodup (fun t => decide (t ∈ A ∧ t ∉ H)),
    nodup (fun t => decide (t ∉ A ∧ t ∈ H)),
    by simp [group], by simp [group], by simp [group]⟩

theorem Parts.swap (parts : Parts E A H G U W) : Parts E H A G W U :=
  ⟨parts.ng, parts.nw, parts.nu, by simp [parts.g, and_comm],
    by simp [parts.w, and_comm], by simp [parts.u, and_comm]⟩

theorem Parts.cover (parts : Parts E A H G U W) (nd : E.Nodup) :
    E.length ≤ G.length + U.length + H.length := by
  have sub : E ⊆ G ++ U ++ H := by
    intro t ht
    by_cases ah : t ∈ A <;> by_cases hh : t ∈ H <;>
      simp [parts.g, parts.u, ht, ah, hh]
  simpa only [List.length_append] using nd.length_le_of_subset sub

theorem Parts.one (parts : Parts E A H G U W) (frame : Frame c h k d E i j)
    (la : A.length + 1 = h) (lh : H.length = k) :
    d ≤ G.length + U.length ∧ d + 1 ≤ G.length + W.length := by
  have := parts.cover frame.nd
  have := parts.swap.cover frame.nd
  have := frame.target
  omega

theorem Parts.both (parts : Parts E A H G U W) (frame : Frame c h k d E i j)
    (la : A.length + 1 = h) (lh : H.length + 1 = k) :
    d + 1 ≤ G.length + U.length ∧ d + 1 ≤ G.length + W.length := by
  have := parts.cover frame.nd
  have := parts.swap.cover frame.nd
  have := frame.target
  omega

/-- Repeated questions are counted against the total budget. -/
theorem untouched {Q : List (Fin m)} (nd : A.Nodup) (size : Q.length < A.length) :
    ∃ t ∈ A, t ∉ Q := by
  apply Classical.byContradiction
  intro none
  have sub : A ⊆ Q := fun {t} ht => Decidable.byContradiction fun h => none ⟨t, ht, h⟩
  exact Nat.not_le_of_lt size (nd.length_le_of_subset sub)

end Transfers
