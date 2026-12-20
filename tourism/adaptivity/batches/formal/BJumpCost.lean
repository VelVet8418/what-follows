import BJumpList

/-!
# Charging one extra question

The extra transfer can start at either endpoint. If a large companion
can donate, commit to the passing endpoint. If the other witness uses
the companion and has mass to give it, commit to the failing endpoint.
-/

namespace Transfers.Batch.JumpRule

variable {m : Nat} {c z x y : Row m} {R d e : Nat} {u v : Int}
  {E V M : List (Fin m)} {i j a b h g t : Fin m}

def Bonus (c z : Row m) (v : Int) (i a h : Fin m) : Prop :=
  (z i < z a ∧ z h + 2 ≤ z a ∧ z h + 1 ≤ c h) ∨
  (0 < z h ∧ z a + 1 ≤ c a ∧ v < (↑(other c z a + other c z h) : Int))

def Extra (c z : Row m) (v : Int) (i a h : Fin m) (V : List (Fin m)) (e : Nat) : Prop :=
  0 < e → e = 1 ∧ a ∉ V ∧ h ∉ V ∧ a ≠ h ∧ Bonus c z v i a h

theorem no_extra : Extra c z v i a h V 0 := fun lt => False.elim (Nat.lt_irrefl _ lt)

/-- The pair can be used in either order. A later transfer changes the
decision even if the algorithm observes all of V. -/
theorem charge (jump : Jump c R u E z i j a) (hx : Feasible c R x) (hy : Feasible c R y)
    (mg : g ∈ V) (gt : g ≠ t) (fixed : a ∉ V → t = a)
    (xg : x g = z i) (yg : y g = z i + 1) (xt : x t = z a) (yt : y t = z a)
    (small : ∀ k, k ≠ g → k ≠ t → x k ≤ min (z i) (z a) ∧ y k ≤ min (z i) (z a))
    (off : ∀ k, k ∉ V → x k = z k ∧ y k = z k)
    (second : Above (other c y) v) (extra : Extra c z v i a h V e) :
    Reserve c R (vote c u v) V e x y ∨ Reserve c R (vote c u v) V e y x := by
  have cap := jump.cap
  have no : ¬ Above x u := by
    apply below_pair gt.symm (by omega)
    intro k kg kt
    rw [xg, xt]
    exact (small k kg kt).1
  have yes : vote c u v y = true := vote_true.mpr ⟨⟨g, t, gt, by omega⟩, second⟩
  have ne : vote c u v x ≠ vote c u v y :=
    fun eq => no (vote_true.mp (eq.trans yes)).1
  by_cases zero : e = 0
  · exact .inl ⟨hx, hy, ne, fun _ short => False.elim (by omega)⟩
  obtain ⟨one, ma, mh, ah, bonus⟩ := extra (by omega)
  have gh : g ≠ h := fun eq => mh (eq ▸ mg)
  have ta := fixed ma
  subst t
  obtain ⟨xh, yh⟩ := off h mh
  rcases bonus with ⟨big, gap, fit⟩ | ⟨positive, fits, pair⟩
  · obtain ⟨w, hw, tr⟩ := move_unit hy ah (by omega) (by omega)
    have := tr.loss
    have := tr.gain
    have wg := tr.off g gt gh
    have := (small h gh.symm ah.symm).2
    have nw : ¬ Above w u := by
      apply below_pair gt.symm (by omega)
      intro k kg ka
      by_cases kh : k = h
      · subst k
        omega
      rw [← tr.off k ka kh]
      have := (small k kg ka).2
      omega
    refine .inl ⟨hx, hy, ne, ?_⟩
    intro Q short
    have nil := List.length_eq_zero_iff.mp (show Q.length = 0 by omega)
    exact ⟨w, hw, fun eq => nw (vote_true.mp (eq.trans yes)).1,
      fun k hk => (transfer_agree tr ma mh k hk).symm, by simp [Agree, nil]⟩
  · obtain ⟨w, hw, tr⟩ := move_unit hx ah.symm (by omega) (by omega)
    have := tr.loss
    have := tr.gain
    have wg := tr.off g gh gt
    have good : vote c u v w = true := by
      refine vote_true.mpr ⟨⟨g, a, gt, by omega⟩, ⟨a, h, ah, ?_⟩⟩
      have := hx.1 h
      have := hw.1 a
      unfold other at pair ⊢
      omega
    refine .inr ⟨hy, hx, ne.symm, ?_⟩
    intro Q short
    have nil := List.length_eq_zero_iff.mp (show Q.length = 0 by omega)
    exact ⟨w, hw, fun eq => no (vote_true.mp (eq.symm.trans good)).1,
      fun k hk => (transfer_agree tr mh ma k hk).symm, by simp [Agree, nil]⟩

private theorem reorder_play {P Q : Row m → Row m → Prop}
    (play : Plays V z P) (finish : ∀ x y, P x y → Q x y ∨ Q y x) : Plays V z Q := by
  induction play with
  | last final =>
    obtain ⟨x, y, pair, agree⟩ := final
    rcases finish x y pair with forward | reverse
    · exact .last ⟨x, y, forward, agree⟩
    · exact .last ⟨y, x, reverse, fun k kg kf => (agree k kg kf).symm⟩
  | step nd ne answer _ ih => exact .step nd ne answer (fun i hi => ih i hi finish)

/-- A second-row witness outside the ordinary positions keeps its sum
or improves it, including the case that it uses the marked donor. -/
theorem marked_cost {p : Fin m}
    (ok : AdaptiveAtMost c R (vote c u v) d) (jump : Jump c R u E z i j a)
    (otherPass : Other c z v i b h) (nd : M.Nodup) (mi : i ∈ M) (mj : j ∉ M)
    (room : ∀ k ∈ M, z i + 1 ≤ c k) (fits : a ∈ M → z a ≤ z i + 1)
    (size : 2 + (if a ∈ M then 1 else 0) ≤ M.length) (mb : b ∉ M) (mh : h ∉ M)
    (extra : Extra c z v i a p (j :: M) e) : M.length + e ≤ d := by
  have game := list_rule jump nd mi mj room fits size
  have valid : Plays (j :: M) z (Reserve c R (vote c u v) (j :: M) e) := by
    apply reorder_play game
    rintro x y ⟨g, t, ends⟩
    apply charge jump ends.hx ends.hy (List.mem_cons_of_mem j ends.mg) ends.gt
      (fun miss => ends.fixed (fun h => miss (List.mem_cons_of_mem _ h)))
      ends.xg ends.yg ends.xt ends.yt ends.small ends.off _ extra
    have keep (k : Fin m) (hk : k ∉ M) : y k ≤ z k := by
      by_cases kj : k = j
      · subst k
        exact ends.donor.2
      · exact Nat.le_of_eq (ends.off k (by simp [kj, hk])).2
    refine ⟨b, h, otherPass.pq, ?_⟩
    have := keep b mb
    have := keep h mh
    have pass := otherPass.pass
    unfold other at pass ⊢
    omega
  have bound := play_lower ok valid
  rw [List.length_cons] at bound
  omega

/-- Erase two possible exclusions. Only distinct exclusions in E can
remove two columns. -/
theorem pool {p : Fin m} {L : List (Fin m)}
    (s : Setup c R d u v E p L) (a b : Fin m) :
    ∃ G : List (Fin m), G.Nodup ∧ (∀ k, k ∈ G ↔ k ∈ E ∧ k ≠ a ∧ k ≠ b) ∧
      d ≤ G.length + 1 ∧
      (G.length + 1 ≤ d → a ∈ E ∧ b ∈ E ∧ a ≠ b) := by
  obtain ⟨G, nd, mem, count, exactCase⟩ := avoid_columns s.nd [a, b]
  have := s.len
  simp only [List.length_cons, List.length_nil] at count exactCase
  refine ⟨G, nd, fun k => by simp [mem], by omega, ?_⟩
  intro small
  obtain ⟨clean, sub⟩ := exactCase (by omega)
  exact ⟨sub (by simp), sub (by simp), by simpa using clean⟩

#print axioms charge
#print axioms marked_cost

end Transfers.Batch.JumpRule
