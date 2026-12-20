import BJumpCost

/-!
# A second-row pair in the large columns

The list rule excludes any pair avoiding i with a member outside E.
If a is strictly larger than i and overlaps the witness, both directions
of the extra transfer are unavailable. Hence a is full and can be
replaced in the second-row pair.
-/

namespace Transfers.Batch.JumpRule

variable {m : Nat} {c z : Row m} {R d e : Nat} {u v : Int}
  {E L G : List (Fin m)} {p i j a b h q : Fin m}

theorem fresh (s : Setup c R d u v E p L) (a b : Fin m) :
    ∃ k ∈ E, k ≠ a ∧ k ≠ b := by
  obtain ⟨G, _, mem, count, _⟩ := pool s a b
  cases G with
  | nil =>
    have := s.three
    simp at count
    omega
  | cons k G => exact ⟨k, (mem k).mp List.mem_cons_self⟩

private theorem avoid_i (s : Setup c R d u v E p L) (jump : Jump c R u E z i j a)
    (pass : Above (other c z) v) : ∃ b h, Other c z v i b h := by
  have replace (r : Fin m) : ∃ k, k ≠ r ∧ k ≠ i ∧ other c z i ≤ other c z k := by
    obtain ⟨k, hk, ka, kr⟩ := fresh s a r
    have ki : k ≠ i := fun e => jump.mi (e ▸ hk)
    have := jump.small k ki ka
    have := s.dom k hk i jump.mi
    refine ⟨k, kr, ki, ?_⟩
    unfold other
    omega
  obtain ⟨b, h, bh, big⟩ := pass
  by_cases bi : b = i
  · subst b
    obtain ⟨k, kh, ki, le⟩ := replace h
    exact ⟨k, h, ki, bh.symm, kh, by omega⟩
  by_cases hi : h = i
  · subst h
    obtain ⟨k, kb, ki, le⟩ := replace b
    exact ⟨k, b, ki, bi, kb, by omega⟩
  exact ⟨b, h, bi, hi, bh, big⟩

private theorem cost (s : Setup c R d u v E p L)
    (jump : Jump c R u E z i j a) (test : Other c z v i b h)
    (nd : G.Nodup) (free : ∀ k ∈ G, k ∈ E ∧ k ≠ b ∧ k ≠ h)
    (count : d ≤ G.length + 1) (fits : a ∈ G → z a ≤ z i + 1)
    (extra : Extra c z v i a q (j :: i :: G) e) : G.length + 1 + e ≤ d := by
  have ig : i ∉ G := fun hit => jump.mi (free _ hit).1
  have jg : j ∉ G := fun hit => jump.mj (free _ hit).1
  have bg : b ∉ G := fun hit => (free _ hit).2.1 rfl
  have hg : h ∉ G := fun hit => (free _ hit).2.2 rfl
  apply marked_cost s.ok jump test (List.nodup_cons.mpr ⟨ig, nd⟩)
    List.mem_cons_self (by simp [jump.ij.symm, jg]) _ _ _
    (by simp [test.pi, bg]) (by simp [test.qi, hg]) extra
  · intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact jump.room
    · exact Nat.le_trans jump.room (s.dom k (free k hk).1 i jump.mi)
  · intro hit
    exact fits ((List.mem_cons.mp hit).resolve_left jump.ai)
  · have := s.three
    rw [List.length_cons]
    split <;> omega

private theorem inside (s : Setup c R d u v E p L)
    (jump : Jump c R u E z i j a) (test : Other c z v i b h) : h ∈ E := by
  apply Classical.byContradiction
  intro outside
  obtain ⟨G, nd, mem, count, tight⟩ := pool s a b
  have free (k) (hk : k ∈ G) : k ∈ E ∧ k ≠ b ∧ k ≠ h := by
    obtain ⟨hk, _, kb⟩ := (mem k).mp hk
    exact ⟨hk, kb, fun eq => outside (eq ▸ hk)⟩
  have ag : a ∉ G := fun hit => ((mem a).mp hit).2.1 rfl
  have base := cost (q := b) s jump test nd free count (fun hit => False.elim (ag hit)) no_extra
  obtain ⟨ha, hb, ab⟩ := tight (by omega)
  by_cases fits : z a ≤ z i + 1
  · have extended (k) (hk : k ∈ a :: G) : k ∈ E ∧ k ≠ b ∧ k ≠ h := by
      rcases List.mem_cons.mp hk with rfl | hG
      · exact ⟨ha, ab, fun eq => outside (eq ▸ ha)⟩
      · exact free k hG
    have more := cost (q := b) s jump test (List.nodup_cons.mpr ⟨ag, nd⟩)
      extended (by rw [List.length_cons]; omega) (fun _ => fits) no_extra
    rw [List.length_cons] at more
    omega
  · have bonus : Extra c z v i a b (j :: i :: G) 1 := by
      intro _
      have bg : b ∉ G := fun hit => (free _ hit).2.1 rfl
      have bj : b ≠ j := fun eq => jump.mj (eq ▸ hb)
      have := jump.small b test.pi ab.symm
      have := Nat.le_trans jump.room (s.dom b hb i jump.mi)
      exact ⟨rfl, by simp [jump.aj, jump.ai, ag], by simp [bj, test.pi, bg],
        ab, .inl ⟨by omega, by omega, by omega⟩⟩
    have more := cost s jump test nd free count (fun hit => False.elim (ag hit)) bonus
    omega

/-- When a is the strictly larger member of the first-row pair and
also belongs to a second-row witness, it has no room for another unit.
The other member must already contain a positive first-row entry. -/
theorem overlap_forced (s : Setup c R d u v E p L) (jump : Jump c R u E z i j a)
    (hh : h ∈ E) (ah : a ≠ h)
    (pass : v < (↑(other c z a + other c z h) : Int)) (big : z i < z a) :
    0 < z h ∧ z a = c a := by
  obtain ⟨G, nd, mem, count, _⟩ := pool s a h
  have free (k) (hk : k ∈ G) := (mem k).mp hk
  have ag : a ∉ G := fun hit => (free _ hit).2.1 rfl
  have hg : h ∉ G := fun hit => (free _ hit).2.2 rfl
  have hi : h ≠ i := fun eq => jump.mi (eq ▸ hh)
  have hj : h ≠ j := fun eq => jump.mj (eq ▸ hh)
  have test : Other c z v i a h := ⟨jump.ai, hi, ah, pass⟩
  have no : ¬ Bonus c z v i a h := by
    intro bonus
    have extra : Extra c z v i a h (j :: i :: G) 1 := fun _ =>
      ⟨rfl, by simp [jump.aj, jump.ai, ag], by simp [hj, hi, hg], ah, bonus⟩
    have more := cost s jump test nd free count (fun hit => False.elim (ag hit)) extra
    omega
  have positive : 0 < z h := by
    apply Nat.lt_of_not_ge
    intro zero
    have := jump.small j jump.ij.symm jump.aj.symm
    have := jump.pos
    have := s.pos h
    exact no (.inl ⟨big, by omega, by omega⟩)
  refine ⟨positive, Nat.le_antisymm (jump.hz.1 a) ?_⟩
  exact Nat.le_of_not_gt (fun room => no (.inr ⟨positive, room, pass⟩))

/-- Keep a witness on the original row. In the strict case we can
always keep the companion out of this pair. -/
theorem choose_second (s : Setup c R d u v E p L) (jump : Jump c R u E z i j a)
    (pass : Above (other c z) v) :
    ∃ b h, b ∈ E ∧ h ∈ E ∧ b ≠ h ∧ v < (↑(other c z b + other c z h) : Int) ∧
      (z i < z a → a ≠ b ∧ a ≠ h) := by
  have replace (k : Fin m) (hk : k ∈ E) (ak : a ≠ k)
      (test : v < (↑(other c z a + other c z k) : Int)) (big : z i < z a) :
      ∃ g ∈ E, g ≠ a ∧ g ≠ k ∧ v < (↑(other c z g + other c z k) : Int) := by
    have := (overlap_forced s jump hk ak test big).2
    obtain ⟨g, hg, ga, gk⟩ := fresh s a k
    refine ⟨g, hg, ga, gk, ?_⟩
    unfold other at test ⊢
    omega
  obtain ⟨b, h, test⟩ := avoid_i s jump pass
  have hh := inside s jump test
  have rev : Other c z v i h b :=
    ⟨test.qi, test.pi, test.pq.symm, by rw [Nat.add_comm]; exact test.pass⟩
  have hb := inside s jump rev
  by_cases big : z i < z a
  · by_cases ab : a = b
    · subst b
      obtain ⟨g, hg, ga, gh, ok⟩ := replace h hh test.pq test.pass big
      exact ⟨g, h, hg, hh, gh, ok, fun _ => ⟨ga.symm, test.pq⟩⟩
    by_cases ah : a = h
    · subst h
      obtain ⟨g, hg, ga, gb, ok⟩ := replace b hb rev.pq rev.pass big
      exact ⟨g, b, hg, hb, gb, ok, fun _ => ⟨ga.symm, rev.pq⟩⟩
    exact ⟨b, h, hb, hh, test.pq, test.pass, fun _ => ⟨ab, ah⟩⟩
  · exact ⟨b, h, hb, hh, test.pq, test.pass, fun lt => False.elim (big lt)⟩

#print axioms overlap_forced
#print axioms choose_second

end Transfers.Batch.JumpRule
