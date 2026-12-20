import TriJumpCost

/-!
# Extra queries by a second transfer

When large companions remain, the passing completion has a hidden
transfer to an unused member of the second witness. In the last case
of overlap the transfer can go in either direction.
-/

namespace Transfers.Triple.Jump

variable {m R t b d e : Nat} {c z w x y r : Row m} {u v : Int}
  {A E Y K C G D L M U W Q : List (Fin m)} {i j g f p a h : Fin m}

private theorem separated (ends : Ends c z R u i j A t C (i :: (K ++ G)) x y g f D)
    (ch : One.Choice z i A U K C) (parts : Parts E A Y G U W)
    (hh : h ∈ W) (out : h ∉ j :: i :: (K ++ G)) : h ∉ g :: D := by
  intro hit
  rcases List.mem_cons.mp hit with eq | hd
  · exact out (eq.symm ▸ ends.gf.1)
  have hc := (ends.inside h hd).resolve_left out
  exact ((parts.w h).mp hh).2.1 (ch.split.mem_iff.mp (List.mem_append_right _ hc))

/-- If all companions clear the raised level, the cut at success
can use that stronger separating value. -/
theorem raised_cut (ends : Ends c z R u i j A t C M x y g f D)
    (jump : Cross c z 3 u i j A t) (high : ∀ a ∈ A, z i + 1 ≤ z a) :
    One.Cut y 3 (z i + 1) (u + 1) (g :: D) := by
  refine ⟨ends.raised.nd, ends.raised.len, ends.raised.cap, ?_, ?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ad
    · exact Nat.le_of_eq ends.yg.symm
    obtain ⟨k, hk, eq⟩ := List.mem_map.mp
      (ends.yvals.mem_iff.mp (List.mem_map_of_mem (f := y) ad))
    exact eq ▸ high k hk
  · intro a ha
    exact Nat.le_succ_of_le (Nat.le_trans (ends.raised.low a ha) jump.low)

/-- The pool alone may be long enough. Otherwise the remaining budget
must leave one large fixed companion and a spare witness entry unasked. -/
theorem large_cost (s : Setup c R d u v E p L) (bd : Batch.Boundary p L i j)
    (hz : Feasible c R z) (jump : Cross c z 3 u i j A t) (guard : Guard c z v i j Y)
    (parts : Parts E A Y G U W) (ch : One.Choice z i A U K C) (pos : G ≠ [])
    (large : ∀ Q : List (Fin m), Q.length + G.length + K.length < d →
      (∀ a ∈ A, z i + 1 ≤ z a) ∧ ∃ a ∈ C, a ∉ Q ∧ z i + 1 < z a) : False := by
  have bound : G.length + K.length + 1 + (d - (G.length + K.length)) ≤ d := by
    apply cost s bd hz jump guard parts ch pos
    intro x y g f D ends yes _
    refine .inl ⟨ends.hx, ends.hy,
      fun eq => ends.cut.fails (voteN_true.mp (eq.trans yes)).1, ?_⟩
    intro Q short
    obtain ⟨high, a, ha, aq, big⟩ := large Q (by omega)
    have count := parts.swap.cover s.nd
    have := jump.len
    have := s.len
    obtain ⟨h, hh, hq⟩ := untouched (Q := Q) parts.nw (by omega)
    have av := (pool_of_choice s bd jump parts ch).fixed a ha
    have hv := away s bd parts ch hh
    have hue := separated ends ch parts hh hv
    have he := ((parts.w h).mp hh).1
    have room := Nat.le_trans jump.room (s.dom h he i (s.jump bd).1)
    have ya := (ends.off a av).2
    have := ends.raised.low h hue
    have := jump.low
    obtain ⟨r, hr, fail, same⟩ := One.restore (Q := (j :: i :: (K ++ G)) ++ Q)
      ends.hy (raised_cut ends jump high) (List.mem_cons_of_mem _ (ends.fixed a ha))
      (by omega) hue (by omega) room
      (fun h => (List.mem_append.mp h).elim av aq) (fun h => (List.mem_append.mp h).elim hv hq)
    exact ⟨r, hr, fun eq => fail (voteN_true.mp (eq.trans yes)).1,
      fun k hk => same k (List.mem_append_left _ hk),
      fun k hk => same k (List.mem_append_right _ hk)⟩
  omega

private theorem one_more {F : Row m → Bool}
    (hx : Feasible c R x) (hy : Feasible c R y) (ne : F x ≠ F y)
    (hw : Feasible c R w) (changes : F w ≠ F y) (same : Agree M w y) :
    Reserve c R F M 1 x y := by
  refine ⟨hx, hy, ne, ?_⟩
  intro Q short
  have nil := List.length_eq_zero_iff.mp (show Q.length = 0 by omega)
  exact ⟨w, hw, changes, same, by simp [Agree, nil]⟩

/-- An entry in both witnesses that has positive room in the second row
forces one extra observation, even with a small movable companion. -/
theorem overlap_cost (s : Setup c R d u v E p L) (bd : Batch.Boundary p L i j)
    (hz : Feasible c R z) (jump : Cross c z 3 u i j A t) (guard : Guard c z v i j Y)
    (parts : Parts E A Y G U W) (ch : One.Choice z i A U K C) (pos : G ≠ [])
    (len : Y.length = 3) (ha : a ∈ C) (ay : a ∈ Y) (big : z i + 1 < z a)
    (space : 0 < other c z a) (hh : h ∈ W) (count : d ≤ G.length + K.length + 1) :
    False := by
  have bound : G.length + K.length + 1 + 1 ≤ d := by
    apply cost s bd hz jump guard parts ch pos
    intro x y g f D ends yes prior
    have av := (pool_of_choice s bd jump parts ch).fixed a ha
    have hv := away s bd parts ch hh
    have out := separated ends ch parts hh hv
    have aa := List.mem_cons_of_mem g (ends.fixed a ha)
    have ne : voteN c 3 3 u v x ≠ voteN c 3 3 u v y :=
      fun eq => ends.cut.fails (voteN_true.mp (eq.trans yes)).1
    obtain ⟨xa, ya⟩ := ends.off a av
    obtain ⟨xh, yh⟩ := ends.off h hv
    by_cases zero : z h = 0
    · have := jump.pos
      have := jump.small j (s.jump bd).2.2.symm jump.mj
      have := jump.low
      have room := Nat.le_trans jump.room (s.dom h ((parts.w h).mp hh).1 i (s.jump bd).1)
      obtain ⟨r, hr, fail, same⟩ := One.restore ends.hy ends.raised aa (by omega) out
        (by omega) (by omega) av hv
      exact .inl (one_more ends.hx ends.hy ne hr
        (fun eq => fail (voteN_true.mp (eq.trans yes)).1) same)
    have ha' : h ≠ a := fun eq => out (eq.symm ▸ aa)
    unfold other at space
    obtain ⟨r, hr, tr⟩ := Batch.move_unit ends.hx ha' (by omega) (by omega)
    have good : voteN c 3 3 u v r = true := by
      refine voteN_true.mpr ⟨⟨g :: D, ends.cut.nd, ends.cut.len, ?_⟩,
        Y, guard.data.1, len, ?_⟩
      · have delta := move_sum ends.cut.nd tr
        rw [ite_eq_left aa, ite_eq_right out] at delta
        have := ends.cut.cap
        omega
      · have delta := move_sum guard.data.1 (Batch.comp_transfer tr ends.hx hr)
        rw [ite_eq_left ((parts.w h).mp hh).2.2, ite_eq_left ay] at delta
        have := prior len
        omega
    exact .inr (one_more ends.hy ends.hx ne.symm hr
      (fun eq => ends.cut.fails (voteN_true.mp (eq.symm.trans good)).1)
      (fun k hk => (Batch.transfer_agree tr hv av k hk).symm))
  omega

#print axioms large_cost
#print axioms overlap_cost

end Transfers.Triple.Jump
