import Ordered
import SingleLow
import SingleFinish

/-!
# A single crossing with no column outside both witnesses in the prefix

Reply on i :: K with the old companion values followed by z i + 1.
Elsewhere use the passing table w. If the last place and j are hidden,
the two endpoint completions already suffice. Otherwise a low entry of
W remains unasked. The last place can donate to it until every place
in the pool has been queried. At that point a fixed companion can donate.
-/

namespace Transfers.One

variable {m : Nat} {c z w r : Row m} {R h k d s : Nat} {u v : Int}
  {i j : Fin m} {E A Y Z U W K P D : List (Fin m)}

private theorem split_end (V : List (Fin m)) (ne : V ≠ []) :
    ∃ L g, V = L ++ [g] := by
  obtain ⟨g, L, eq⟩ := List.exists_cons_of_ne_nil (show V.reverse ≠ [] by simpa using ne)
  exact ⟨L.reverse, g, by simpa using congrArg List.reverse eq⟩

/-- Split off the last place g. If g already occurs among the questions
P, no more places are available. -/
private theorem last_reply (nd : (i :: K).Nodup) (loc : (P ++ D).Perm (i :: K))
    (vals : (P ++ D).map r = K.map z ++ [z i + 1]) :
    ∃ L g, (g :: L).Perm (i :: K) ∧ L.map r = K.map z ∧ r g = z i + 1 ∧
      (g ∈ P → D = []) := by
  obtain ⟨L, g, eq, done⟩ :
      ∃ L g, P ++ D = L ++ [g] ∧ (g ∈ P → D = []) := by
    by_cases empty : D = []
    · have ne : P ++ D ≠ [] := by
        intro e
        have len := loc.length_eq
        simp [e] at len
      obtain ⟨L, g, eq⟩ := split_end _ ne
      exact ⟨L, g, eq, fun _ => empty⟩
    obtain ⟨T, g, e⟩ := split_end _ empty
    have dis := (List.nodup_append.mp (loc.nodup_iff.mpr nd)).2.2
    have gd : g ∈ D := by simp [e]
    exact ⟨P ++ T, g, by simp [e], fun gp => False.elim (dis g gp g gd rfl)⟩
  rw [eq] at loc
  rw [eq, List.map_append, List.map_cons, List.map_nil] at vals
  have rev := congrArg List.reverse vals
  simp only [List.reverse_append] at rev
  change r g :: (L.map r).reverse = (z i + 1) :: (K.map z).reverse at rev
  obtain ⟨rg, tails⟩ := List.cons.inj rev
  have perm : ([g] ++ L).Perm (L ++ [g]) := List.perm_append_comm
  exact ⟨L, g, perm.trans loc, by simpa using congrArg List.reverse tails, rg, done⟩

theorem empty_case (st : Stage c z R h k d u v E i j A s) (_hw : Feasible c R w)
    (tr : Transfer j i z w) (prior : Prior c z w k v E A i j Y Z)
    (parts : Parts E A Y [] U W) (mass : (W.map z).sum ≤ s) : False := by
  obtain ⟨sizeU, sizeW⟩ := parts.one st.frame st.jump.len prior.len
  simp only [List.length_nil, Nat.zero_add] at sizeU sizeW
  have positive : 0 < s := Nat.lt_of_lt_of_le st.jump.pos
    (st.jump.small j st.frame.ij.symm st.jump.mj)
  obtain ⟨K, C, choice, large⟩ := choose_mobile st parts
  have pool : Pool c z i j A Y K C (i :: K) := by
    simpa only [List.append_nil] using prepare st prior parts choice
  have bound : d + 1 ≤ d := by
    apply schedule_values (z := w) (L := K.map z ++ [z i + 1]) st.ok pool.nd (by simp)
    intro P D Q loc outside short r vals off
    obtain ⟨L, g, perm, saved, rg, done⟩ := last_reply pool.nd loc vals
    have base : ∀ a, a ∉ j :: i :: K → r a = z a := by
      intro a ha
      rw [List.mem_cons, not_or] at ha
      have ai : a ≠ i := fun e => ha.2 (e.symm ▸ pool.inc)
      exact (off a ha.2).trans (tr.off a ha.1 ai).symm
    obtain ⟨x, y, X, ends, gx, yg, yj, fixed, rest⟩ :=
      assigned st tr prior parts choice perm saved base
    have inP : P ⊆ i :: K := fun {_} hp => loc.subset (List.mem_append.mpr (.inl hp))
    have gb : g ∈ i :: K := perm.subset List.mem_cons_self
    have gq : g ∉ Q := fun e => outside g e gb
    have jp : j ∉ P := fun e => pool.miss (inP e)
    have agrees : Agree (P ++ Q) r y := by
      intro a _
      by_cases ag : a = g
      · rw [ag, rg, yg]
      by_cases aj : a = j
      · rw [aj, off j pool.miss, yj, tr.loss]
        omega
      exact (rest a ag aj).2.symm
    by_cases free : g ∉ P ∧ j ∉ Q
    · refine ⟨x, y, ends.hx, ends.hy, ends.flip, ?_, agrees⟩
      intro a ha
      have mg : g ∉ P ++ Q := by simp [free.1, gq]
      have mj : j ∉ P ++ Q := by simp [jp, free.2]
      exact (rest a (fun e => mg (e ▸ ha)) (fun e => mj (e ▸ ha))).1.symm
    have slack : (Q.erase j).length + 1 < W.length := by
      by_cases jq : j ∈ Q
      · have := List.length_pos_of_mem jq
        rw [List.length_erase_of_mem jq]
        omega
      have gp : g ∈ P := Decidable.byContradiction fun e => free ⟨e, jq⟩
      have := List.length_pos_of_mem gp
      rw [List.erase_of_not_mem jq]
      omega
    obtain ⟨b, bw, bq', low⟩ := find_slack parts.nw positive mass (Q.erase j) slack
    obtain ⟨be, _, by'⟩ := (parts.w b).mp bw
    have bj : b ≠ j := fun e => st.frame.mj (e ▸ be)
    have bi : b ≠ i := fun e => st.frame.mi (e ▸ be)
    have bq : b ∉ Q := fun e => bq' ((List.mem_erase_of_ne bj).mpr e)
    have bp : b ∉ P := fun e => pool.avoid b by' bi (inP e)
    have room := Nat.le_trans st.jump.room (st.frame.dom b be).1
    have baseLow := st.jump.low
    have yb : y b < s := by rw [(ends.fixed b bw).2]; exact low
    obtain ⟨a, ax, miss, high⟩ : ∃ a ∈ X, a ∉ P ++ Q ∧ s < y a := by
      by_cases gp : g ∈ P
      · have len := loc.length_eq
        rw [done gp, List.append_nil, List.length_cons] at len
        obtain ⟨a, ac, aq, big⟩ := large Q (by omega)
        obtain ⟨ax, ya⟩ := fixed a ac
        have ap : a ∉ P := fun e => pool.fixed a ac (inP e)
        exact ⟨a, ax, by simp [ap, aq], by omega⟩
      · exact ⟨g, gx, by simp [gp, gq], by omega⟩
    obtain ⟨f, hf, fail, same⟩ := restore ends.hy ends.raised ax high (ends.sep b bw)
      yb (by omega) miss (by simp [bp, bq])
    exact ⟨f, y, hf, ends.hy, fun e => fail (voteN_true.mp (e.trans ends.passing)).1,
      fun a ha => (agrees a ha).trans (same a ha).symm, agrees⟩
  omega

#print axioms empty_case

end Transfers.One
