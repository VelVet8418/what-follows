import SinglePool

/-!
# Counting movable companions and finding an unqueried low entry

These statements do not require queries to be distinct. A repeated
question consumes one place in Q without covering another coordinate.
-/

namespace Transfers.One

variable {m : Nat} {c z : Row m} {R h k d s : Nat} {u v : Int}
  {E A Y G U W : List (Fin m)} {i j : Fin m}

/-- Select every companion in U that fits even at capacity z i + 1.
If Q and the selected companions together are too few to cover U,
an unqueried fixed companion lies strictly above the threshold. -/
theorem choose_mobile (st : Stage c z R h k d u v E i j A s)
    (parts : Parts E A Y G U W) :
    ∃ K C, Choice z i A U K C ∧ ∀ Q : List (Fin m), Q.length + K.length < U.length →
      ∃ a ∈ C, a ∉ Q ∧ s < z a := by
  let mobile := fun a : Fin m => decide (a ∈ U ∧ z a ≤ z i + 1)
  let K := A.filter mobile
  let C := A.filter (fun a => !mobile a)
  have split : (K ++ C).Perm A := List.filter_append_perm mobile A
  have fits : ∀ a ∈ K, a ∈ U ∧ z a ≤ z i + 1 := fun _ ha =>
    of_decide_eq_true (List.mem_filter.mp ha).2
  refine ⟨K, C, ⟨split, fun {_} ha => (fits _ ha).1, fun a ha => (fits a ha).2⟩, ?_⟩
  intro Q short
  obtain ⟨a, ha, miss⟩ := untouched (Q := Q ++ K) parts.nu (by rwa [List.length_append])
  rw [List.mem_append, not_or] at miss
  have aa := ((parts.u a).mp ha).2.1
  have ac := (List.mem_append.mp (split.mem_iff.mpr aa)).resolve_left miss.2
  have big : ¬ z a ≤ z i + 1 := fun e => miss.2 (by simp [K, mobile, aa, ha, e])
  have := st.jump.low
  exact ⟨a, ac, miss.1, by omega⟩

/-- With at most s units on W, two distinct unqueried places cannot
both have value at least s when s is positive. -/
theorem find_slack (nd : W.Nodup) (pos : 0 < s) (mass : (W.map z).sum ≤ s)
    (Q : List (Fin m)) (size : Q.length + 1 < W.length) :
    ∃ w ∈ W, w ∉ Q ∧ z w < s := by
  obtain ⟨a, ha, aq⟩ := untouched (Q := Q) nd (by omega)
  by_cases low : z a < s
  · exact ⟨a, ha, aq, low⟩
  obtain ⟨b, hb, miss⟩ := untouched (Q := a :: Q) nd size
  rw [List.mem_cons, not_or] at miss
  have rest := nd.mem_erase_iff.mpr ⟨miss.1, hb⟩
  rw [((List.perm_cons_erase ha).map z).sum_nat, List.map_cons, List.sum_cons,
    ((List.perm_cons_erase rest).map z).sum_nat, List.map_cons, List.sum_cons] at mass
  exact ⟨b, hb, miss.2, by omega⟩

/-- Set aside one last reply from G. Both that reply and all preceding
ones are bounded by s since no member of G lies on the selected peak. -/
theorem split_small (st : Stage c z R h k d u v E i j A s)
    (parts : Parts E A Y G U W) (ne : 0 < G.length) :
    ∃ L last, (L ++ [last]).Perm (G.map z) ∧ (∀ n ∈ L, n ≤ s) ∧ last ≤ s := by
  obtain ⟨L, last, perm, _⟩ := split_last (G.map z) (by rwa [List.length_map])
  have low : ∀ n ∈ L ++ [last], n ≤ s := by
    intro n hn
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (perm.mem_iff.mp hn)
    obtain ⟨te, ta, _⟩ := (parts.g t).mp ht
    exact st.jump.small t (fun e => st.frame.mi (e ▸ te)) ta
  exact ⟨L, last, perm, fun n hn => low n (List.mem_append.mpr (.inl hn)), low last (by simp)⟩

#print axioms choose_mobile
#print axioms find_slack
#print axioms split_small

end Transfers.One
