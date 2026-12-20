import JointRich
import JointSparse
import Mass
import Parts
import WitnessN
import Uniform
import SmallEndpoint

/-!
# Two simultaneous crossings

If both exclusive parts have enough mass, distribute each in turn. The
second redistribution leaves the marked positions of the first intact.
Otherwise exchange the rows when needed so that U has little mass. In
that case the only remaining outcome is a new transfer with just one
failing row, to which the single-crossing argument applies.
-/

namespace Transfers

variable {m : Nat} {c z y : Row m} {R h k d s t : Nat} {u v : Int}
  {i j : Fin m} {E A H G U W Q : List (Fin m)}

private theorem back_cross (st : Stage c z R h k d u v E i j A s) :
    Cross c (other c (other c z)) h u i j A s := by
  rw [other_other st.hz]
  exact st.jump

/-- Choose the smaller-capacity endpoint as first recipient after both
positive sets have been prepared. -/
private theorem rich_finish (st : Stage c z R h k d u v E i j A s)
    (cy : Cross c (other c z) k v j i H t) (parts : Parts E A H G U W)
    (left : ∀ Q : List (Fin m), Q.length < d - G.length →
      ∃ a ∈ U, a ∉ Q ∧ 0 < other c z a)
    (right : ∀ Q : List (Fin m), Q.length < d - G.length →
      ∃ a ∈ W, a ∉ Q ∧ 0 < z a) : False := by
  by_cases order : c i ≤ c j
  · exact joint_rich st cy parts order left right
  apply joint_rich (swap_stage st cy) (back_cross st) parts.swap (by omega) _ left
  rw [other_other st.hz]
  exact right

private theorem both_rich (st : Stage c z R h k d u v E i j A s)
    (cy : Cross c (other c z) k v j i H t) (parts : Parts E A H G U W)
    (enoughU : d - G.length ≤ (U.map (other c z)).sum)
    (enoughW : d - G.length ≤ (W.map z).sum) : False := by
  obtain ⟨sizeU, sizeW⟩ := parts.both st.frame st.jump.len cy.len
  have disjoint (a) (ha : a ∈ U) : a ∉ W :=
    fun hw => ((parts.w a).mp hw).2.1 ((parts.u a).mp ha).2.1
  obtain ⟨x, s', sx, cx, off, left⟩ :=
    rich_mass st cy parts (d - G.length) (by omega) enoughU
  have stable : ∀ a ∈ W, x a = z a :=
    fun a ha => off a (fun hu => disjoint a hu ha)
  have still : d - G.length ≤ (W.map (other c (other c x))).sum := by
    rw [other_other sx.hz, List.map_congr_left stable]
    exact enoughW
  obtain ⟨y, t', sy, cy', off', right⟩ :=
    rich_mass (swap_stage sx cx) (back_cross sx) parts.swap (d - G.length) (by omega) still
  apply rich_finish sy cy' parts.swap right
  intro Q short
  obtain ⟨a, ha, aq, pos⟩ := left Q short
  refine ⟨a, ha, aq, ?_⟩
  rw [off' a (disjoint a ha)]
  exact pos

/-- Among two unasked columns sharing at most one unit of total mass
at least one has value zero. -/
private theorem untouched_zero (nd : U.Nodup) (mass : (U.map y).sum ≤ 1)
    (size : Q.length + 2 ≤ U.length) : ∃ a ∈ U, a ∉ Q ∧ y a = 0 := by
  obtain ⟨a, ha, aq⟩ := untouched (Q := Q) nd (by omega)
  by_cases zero : y a = 0
  · exact ⟨a, ha, aq, zero⟩
  obtain ⟨b, hb, bq⟩ := untouched (Q := a :: Q) nd (by rw [List.length_cons]; omega)
  rw [List.mem_cons, not_or] at bq
  have rest := (List.mem_erase_of_ne bq.1).mpr hb
  rw [((List.perm_cons_erase ha).map y).sum_nat, List.map_cons, List.sum_cons,
    ((List.perm_cons_erase rest).map y).sum_nat, List.map_cons, List.sum_cons] at mass
  exact ⟨b, hb, bq.2, by omega⟩

/-- In the low-mass case, all branches except concentration contradict
the depth bound directly. Concentration gives a single-crossing instance. -/
private theorem poor_left (st : Stage c z R h k d u v E i j A s)
    (cy : Cross c (other c z) k v j i H t) (parts : Parts E A H G U W)
    (poor : (U.map (other c z)).sum < d - G.length) :
    ∃ z' s' w, Stage c z' R h k d u v E i j A s' ∧ Feasible c R w ∧ Transfer j i z' w ∧
      AboveN (other c z') k v ∧ AboveN (other c w) k v := by
  obtain ⟨sizeU, sizeW⟩ := parts.both st.frame st.jump.len cy.len
  have positive := cy.pos
  have threshold := cy.small i st.frame.ij cy.mj
  by_cases one : t = 1
  · by_cases mass : 2 ≤ (U.map (other c z)).sum
    · by_cases room : ∃ a ∈ U, s + 2 ≤ c a
      · exact concentrate_mass st cy parts one mass room
      have tight : ∀ a ∈ U, c a < s + 2 :=
        fun a ha => Nat.lt_of_not_ge fun h => room ⟨a, ha, h⟩
      exact False.elim (uniform_sparse st cy parts one mass poor tight)
    have fit : t ≤ c i := by unfold other at positive; omega
    apply False.elim
    apply joint_sparse (swap_stage st cy) (back_cross st) parts.swap sizeW _ fit
    intro Q short
    obtain ⟨a, ha, aq, zero⟩ :=
      untouched_zero (y := other c z) (Q := Q) parts.nu (by omega) (by omega)
    exact ⟨a, ha, aq, by omega⟩
  obtain ⟨x, s', sx, cx, _, low⟩ := sparse_mass st cy parts (by omega)
  apply False.elim
  by_cases tiny : c i < t
  · exact small_endpoint sx cx parts tiny low
  apply joint_sparse (swap_stage sx cx) (back_cross sx) parts.swap sizeW _ (by omega)
  intro Q short
  obtain ⟨a, ha, aq⟩ := untouched (Q := Q) parts.nu (by omega)
  have := low a ha
  exact ⟨a, ha, aq, by omega⟩

/-- Two simultaneous crossings force more than d questions whenever
the corresponding single-crossing instances do. Either row may assume
the first role, with its own total, peak length and cap. -/
theorem jointN (st : Stage c z R h k d u v E i j A s)
    (cy : Cross c (other c z) k v j i H t)
    (solo : ∀ {z' w : Row m} {R' h' k' : Nat} {u' v' : Int} {i' j' : Fin m}
      {A' : List (Fin m)} {s' : Nat},
      Stage c z' R' h' k' d u' v' E i' j' A' s' → Feasible c R' w → Transfer j' i' z' w →
        AboveN (other c z') k' v' → AboveN (other c w) k' v' → False) : False := by
  obtain ⟨G, U, W, parts⟩ := parts_exists st.frame.nd A H
  by_cases poorU : (U.map (other c z)).sum < d - G.length
  · obtain ⟨x, s', w, sx, hw, tr, before, after⟩ := poor_left st cy parts poorU
    exact solo sx hw tr before after
  by_cases poorW : (W.map z).sum < d - G.length
  · have poor' : (W.map (other c (other c z))).sum < d - G.length := by
      rw [other_other st.hz]
      exact poorW
    obtain ⟨x, t', w, sx, hw, tr, before, after⟩ :=
      poor_left (swap_stage st cy) (back_cross st) parts.swap poor'
    exact solo sx hw tr before after
  exact both_rich st cy parts (by omega) (by omega)

#print axioms jointN

end Transfers
