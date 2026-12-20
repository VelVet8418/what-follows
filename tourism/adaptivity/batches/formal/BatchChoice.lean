import BatchDirection
import TwoBatch

/-!
# The first list and its two possible continuation columns
-/

namespace Transfers

variable {m : Nat}

/-- On the replies of x to q, a query to i suffices. -/
def DecidesOn (c : Row m) (R : Nat) (f : Row m → Bool)
    (q : List (Fin m)) (x : Row m) (i : Fin m) : Prop :=
  ∀ y z, Feasible c R y → Feasible c R z → Agree q y x → Agree q z x →
    y i = z i → f y = f z

/-- Ask E except for b, then choose between b and p. -/
def BatchChoice (c : Row m) (R : Nat) (f : Row m → Bool)
    (E : List (Fin m)) (p b : Fin m) : Prop :=
  ∀ x, Feasible c R x →
    DecidesOn c R f (E.erase b) x b ∨ DecidesOn c R f (E.erase b) x p

variable {q q' : List (Fin m)} {x y z c : Row m} {R d : Nat} {p b : Fin m}
  {f : Row m → Bool}

theorem Agree.symm (h : Agree q x y) : Agree q y x := fun i hi => (h i hi).symm

theorem Agree.trans (h : Agree q x y) (h' : Agree q y z) : Agree q x z :=
  fun i hi => (h i hi).trans (h' i hi)

theorem Agree.restrict (h : Agree q x y) (sub : q' ⊆ q) : Agree q' x y :=
  fun i hi => h i (sub hi)

theorem Agree.other_row (h : Agree q x y) (c : Row m) : Agree q (other c x) (other c y) :=
  fun i hi => congrArg (c i - ·) (h i hi)

theorem BatchChoice.cost (ch : BatchChoice c R f q p b) (hb : b ∈ q) :
    TwoBatchAtMost c R f q.length := by
  apply two_batch_iff.mpr
  refine ⟨q.erase b, ?_⟩
  intro x hx
  have len (i : Fin m) : (q.erase b).length + [i].length ≤ q.length := by
    have := List.length_pos_of_mem hb
    rw [List.length_erase_of_mem hb, List.length_singleton]
    omega
  rcases ch x hx with ask | ask
  · exact ⟨[b], len _, fun y z hy hz ay az same => ask y z hy hz ay az
      (same b List.mem_cons_self)⟩
  · exact ⟨[p], len _, fun y z hy hz ay az same => ask y z hy hz ay az
      (same p List.mem_cons_self)⟩

namespace Batch

variable {u v : Int} {E L : List (Fin m)} {a h i j : Fin m} {A t : Nat} {w : Row m}

private theorem vote_other (hx : Feasible c R x) :
    vote c v u (other c x) = vote c u v x := by
  rw [Bool.eq_iff_iff, vote_true, vote_true, Pass, Pass, other_other hx]
  exact and_comm

private theorem exchange_sufficient (hx : Feasible c R x)
    (works : Sufficient c R (vote c u v) q) :
    Sufficient c (total c - R) (vote c v u) q := by
  intro y z hy hz agree
  have back : total c - (total c - R) = R := by have := total_complement hx; omega
  have hy' := other_feasible hy
  have hz' := other_feasible hz
  rw [back] at hy' hz'
  have eq := works _ _ hy' hz' (agree.other_row c)
  rw [vote_other hy, vote_other hz] at eq
  exact eq

private theorem exchange_branch
    (ok : DecidesOn c (total c - R) (vote c v u) q (other c x) i) :
    DecidesOn c R (vote c u v) q x i := by
  intro y z hy hz ay az eq
  have out := ok _ _ (other_feasible hy) (other_feasible hz) (ay.other_row c) (az.other_row c)
    (congrArg (c i - ·) eq)
  rw [vote_other hy, vote_other hz] at out
  exact out

theorem exchange_choice (ok : BatchChoice c (total c - R) (vote c v u) E p b) :
    BatchChoice c R (vote c u v) E p b := by
  intro x hx
  exact (ok _ (other_feasible hx)).imp exchange_branch exchange_branch

/-- A decision change preserving E must use the single added column p. -/
theorem change_of_disagreement (s : Setup c R d u v E p L)
    (works : Sufficient c R (vote c u v) (E ++ [p]))
    (hx : Feasible c R x) (hy : Feasible c R y) (same : Agree E x y)
    (flip : vote c u v x ≠ vote c u v y) :
    ∃ z w i j, Change c R u v p L z w i j ∧ Agree E z y := by
  obtain ⟨j, i, mj, mi, z, w, hz, hw, az, aw, tr, ne⟩ := local_flip hx hy same flip
  have bd : Boundary p L i j := by
    have hit := sufficient_iff_covers.mp works j i ⟨z, w, hz, hw, tr, ne⟩
    simp only [List.mem_append, List.mem_singleton, mj, mi, false_or] at hit
    rcases hit with rfl | rfl
    · exact .inr ⟨rfl, (s.off mi).resolve_left tr.distinct.symm⟩
    · exact .inl ⟨rfl, (s.off mj).resolve_left tr.distinct⟩
  by_cases pass : vote c u v z = true
  · have rev : Transfer i j w z :=
      ⟨tr.distinct.symm, tr.gain, tr.loss, fun k ki kj => (tr.off k kj ki).symm⟩
    exact ⟨w, z, j, i, ⟨bd.swap, hw, hz, rev,
      fun hp => ne (pass.trans (vote_true.mpr hp).symm), vote_true.mp pass⟩, aw⟩
  · have yes : vote c u v w = true := by
      rw [← Bool.not_eq_false]
      exact fun no => ne ((Bool.eq_false_iff.mpr pass).trans no.symm)
    exact ⟨z, w, i, j, ⟨bd, hz, hw, tr, fun hp => pass (vote_true.mpr hp), vote_true.mp yes⟩, az⟩

private theorem initial_change (s : Setup c R d u v E p L)
    (works : Sufficient c R (vote c u v) (E ++ [p]))
    (miss : ¬ Sufficient c R (vote c u v) E) :
    ∃ z w i j, Change c R u v p L z w i j := by
  apply Classical.byContradiction
  intro none
  apply miss
  intro x y hx hy same
  apply Decidable.byContradiction
  intro flip
  obtain ⟨z, w, i, j, ch, _⟩ := change_of_disagreement s works hx hy same flip
  exact none ⟨z, w, i, j, ch⟩

/-- If asking b does not work, the same branch contains a boundary
    change. Its original threshold on p determines every completion. -/
theorem Normal.choice (n : Normal c R u v E p L a b h A t)
    (s : Setup c R d u v E p L) (laws : Laws c R u v E p L)
    (rev : Laws c (total c - R) v u E p L)
    (works : Sufficient c R (vote c u v) (E ++ [p])) :
    BatchChoice c R (vote c u v) E p b := by
  intro x hx
  by_cases ask : DecidesOn c R (vote c u v) (E.erase b) x b
  · exact .inl ask
  right
  have change : ∃ z w i j, Change c R u v p L z w i j ∧ Agree (E.erase b) z x := by
    apply Classical.byContradiction
    intro none
    apply ask
    intro y y' hy hy' ay ay' eq
    apply Decidable.byContradiction
    intro flip
    have same : Agree E y y' := by
      intro k hk
      by_cases kb : k = b
      · rw [kb, eq]
      exact (ay.trans ay'.symm) k (s.nd.mem_erase_iff.mpr ⟨kb, hk⟩)
    obtain ⟨z, w, i, j, ch, az⟩ := change_of_disagreement s works hy hy' same flip
    have first := az.restrict (show E.erase b ⊆ E from fun {_} h => List.mem_of_mem_erase h)
    exact none ⟨z, w, i, j, ch, first.trans ay'⟩
  obtain ⟨z, w, i, j, ch, first⟩ := change
  obtain ⟨a', g, o⟩ := n.origin s laws rev ch
  intro y y' hy hy' ay ay' eq
  rw [Bool.eq_iff_iff, o.decision s laws hy (ay.trans first.symm),
    o.decision s laws hy' (ay'.trans first.symm), eq]

theorem two_choices (s : Setup c R d u v E p L) (laws : Laws c R u v E p L)
    (rev : Laws c (total c - R) v u E p L)
    (works : Sufficient c R (vote c u v) (E ++ [p]))
    (miss : ¬ Sufficient c R (vote c u v) E) :
    ∃ b h, b ∈ E ∧ h ∈ E ∧ b ≠ h ∧ BatchChoice c R (vote c u v) E p b ∧
      BatchChoice c R (vote c u v) E p h := by
  obtain ⟨z, w, i, j, ch⟩ := initial_change s works miss
  by_cases fail : ¬ Above z u
  · obtain ⟨a, b, h, A, t, n⟩ := ch.first s laws fail
    exact ⟨b, h, n.hb, n.hh, n.bh, n.choice s laws rev works, n.swap.choice s laws rev works⟩
  · have old : Above z u := Classical.byContradiction fail
    have otherFail : ¬ Above (other c z) v := fun hp => ch.fail ⟨old, hp⟩
    have s' := s.reverse ch.hz
    obtain ⟨a, b, h, A, t, n⟩ := ch.reverse.first s' rev otherFail
    have back : total c - (total c - R) = R := by have := total_complement ch.hz; omega
    have rev' : Laws c (total c - (total c - R)) u v E p L := by rw [back]; exact laws
    have works' := exchange_sufficient ch.hz works
    exact ⟨b, h, n.hb, n.hh, n.bh, exchange_choice (n.choice s' rev rev' works'),
      exchange_choice (n.swap.choice s' rev rev' works')⟩

#print axioms change_of_disagreement
#print axioms Normal.choice
#print axioms two_choices

end Batch
end Transfers
