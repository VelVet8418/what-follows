import DimMass

/-!
# Simultaneous failure when both exclusive parts have sufficient mass

All d - |G| units, rather than an additional spare position, are enough.
-/

namespace Transfers.Dimension

variable {m : Nat} {c z : Row m} {R h k d s t : Nat} {u v : Int}
  {A H E G U W : List (Fin m)} {i j : Fin m}

theorem joint_count (st : Arena c z R h k d u v E i j A s)
    (cy : Cross c (other c z) k v j i H t) (parts : Parts E A H G U W) :
    d ≤ G.length + U.length ∧ d ≤ G.length + W.length := by
  have := parts.cover st.frame.nd
  have := parts.swap.cover st.frame.nd
  have := st.count
  have := st.jump.len
  have := cy.len
  omega

/-- Every untouched column of G dominates both endpoints. -/
theorem free_places (stage : Arena c z R h k d u v E i j A s)
    (parts : Parts E A H G U W) :
    ∀ a ∈ G, a ≠ i ∧ a ≠ j ∧ a ∉ A ∧ a ∉ H ∧ z i + 1 ≤ c a ∧ c j ≤ c a := by
  intro a ha
  obtain ⟨ae, aa, ah⟩ := (parts.g a).mp ha
  obtain ⟨ci, cj⟩ := stage.frame.dom a ae
  exact ⟨fun e => stage.frame.mi (e ▸ ae), fun e => stage.frame.mj (e ▸ ae),
    aa, ah, Nat.le_trans stage.jump.room ci, cj⟩



/-- Both exclusive sets have an untouched positive entry in the
corresponding row. The first row is named so that c i ≤ c j. -/
theorem rich_schedule (stage : Arena c z R h k d u v E i j A s)
    (second : Cross c (other c z) k v j i H t) (parts : Parts E A H G U W)
    (order : c i ≤ c j)
    (left : ∀ Q : List (Fin m), Q.length < d - G.length →
      ∃ a ∈ U, a ∉ Q ∧ 0 < other c z a)
    (right : ∀ Q : List (Fin m), Q.length < d - G.length →
      ∃ w ∈ W, w ∉ Q ∧ 0 < z w) : False := by
  have extra : Joint.Extra c z A H s (d - G.length) := by
    left
    intro Q short
    obtain ⟨a, ha, aq, room⟩ := left Q short
    obtain ⟨w, hw, wq, pos⟩ := right Q short
    obtain ⟨_, aa, ah⟩ := (parts.u a).mp ha
    obtain ⟨_, wa, wh⟩ := (parts.w w).mp hw
    unfold other at room
    exact ⟨⟨a, aa, ah, aq, by omega⟩, ⟨w, wh, wa, wq, pos⟩⟩
  have fit := Nat.le_trans (Nat.le_succ_of_le stage.jump.low) (Nat.le_trans stage.jump.room order)
  have bound := Joint.schedule_bound (K := []) stage.ok stage.hz stage.jump second
    stage.frame.ij parts.ng (free_places stage parts) (List.Perm.refl _) (by simp) fit extra
  omega

private theorem back_cross (st : Arena c z R h k d u v E i j A s) :
    Cross c (other c (other c z)) h u i j A s := by
  rw [other_other st.hz]
  exact st.jump

/-- Choose the smaller-capacity endpoint as first recipient after both
positive sets have been prepared. -/
private theorem rich_finish (lim : Budget c R h k d u v) (st : Arena c z R h k d u v E i j A s)
    (cy : Cross c (other c z) k v j i H t) (parts : Parts E A H G U W)
    (left : ∀ Q : List (Fin m), Q.length < d - G.length →
      ∃ a ∈ U, a ∉ Q ∧ 0 < other c z a)
    (right : ∀ Q : List (Fin m), Q.length < d - G.length →
      ∃ a ∈ W, a ∉ Q ∧ 0 < z a) : False := by
  by_cases order : c i ≤ c j
  · exact rich_schedule st cy parts order left right
  apply rich_schedule (flip_budget lim st cy) (back_cross st) parts.swap (by omega) _ left
  rw [other_other st.hz]
  exact right

theorem both_rich_budget (lim : Budget c R h k d u v) (st : Arena c z R h k d u v E i j A s)
    (cy : Cross c (other c z) k v j i H t) (parts : Parts E A H G U W)
    (enoughU : d - G.length ≤ (U.map (other c z)).sum)
    (enoughW : d - G.length ≤ (W.map z).sum) : False := by
  obtain ⟨sizeU, sizeW⟩ := joint_count st cy parts
  have disjoint (a) (ha : a ∈ U) : a ∉ W :=
    fun hw => ((parts.w a).mp hw).2.1 ((parts.u a).mp ha).2.1
  obtain ⟨x, s', sx, cx, off, left⟩ :=
    distribute_rich st cy parts (d - G.length) (by omega) enoughU
  have stable : ∀ a ∈ W, x a = z a :=
    fun a ha => off a (fun hu => disjoint a hu ha)
  have still : d - G.length ≤ (W.map (other c (other c x))).sum := by
    rw [other_other sx.hz, List.map_congr_left stable]
    exact enoughW
  obtain ⟨y, t', sy, cy', off', right⟩ :=
    distribute_rich (flip_budget lim sx cx) (back_cross sx) parts.swap (d - G.length) (by omega) still
  apply rich_finish (lim.flip sx.hz) sy cy' parts.swap right
  intro Q short
  obtain ⟨a, ha, aq, pos⟩ := left Q short
  refine ⟨a, ha, aq, ?_⟩
  rw [off' a (disjoint a ha)]
  exact pos

theorem both_rich (lim : Limit c R h k d u v) (st : Arena c z R h k d u v E i j A s)
    (cy : Cross c (other c z) k v j i H t) (parts : Parts E A H G U W)
    (enoughU : d - G.length ≤ (U.map (other c z)).sum)
    (enoughW : d - G.length ≤ (W.map z).sum) : False :=
  both_rich_budget lim.budget st cy parts enoughU enoughW

end Transfers.Dimension
