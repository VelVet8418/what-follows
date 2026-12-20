import BatchSharpPlan

/-!
# A lower bound for two batches

For each first list, find one common answer vector such that every two
unasked columns allow opposite completions differing only there. The
completions can depend on the pair. The first answers cannot.
-/

namespace Transfers.BatchSharp

variable {m q : Nat} {c x y z : Row m} {A B C E i j k l r : Fin m}
  {G Q : List (Fin m)}

variable {R d : Nat} {f : Row m → Bool}

def Flip (c : Row m) (R : Nat) (f : Row m → Bool)
    (Q : List (Fin m)) (r : Row m) (i j : Fin m) : Prop :=
  ∃ x y, Feasible c R x ∧ Feasible c R y ∧ f x ≠ f y ∧ Agree Q x r ∧
    ∀ k, k ≠ i → k ≠ j → x k = y k

def Hard (c : Row m) (R : Nat) (f : Row m → Bool)
    (Q : List (Fin m)) (r : Row m) : Prop :=
  ∀ i j, i ∉ Q → j ∉ Q → i ≠ j → Flip c R f Q r i j

theorem Flip.symm (flip : Flip c R f Q z i j) : Flip c R f Q z j i := by
  obtain ⟨x, y, hx, hy, ne, same, off⟩ := flip
  exact ⟨x, y, hx, hy, ne, same, fun k kj ki => off k ki kj⟩

private theorem unasked (short : Q.length + 1 < m) :
    ∃ i j, i ∉ Q ∧ j ∉ Q ∧ i ≠ j := by
  have nd := List.nodup_finRange m
  obtain ⟨i, _, mi⟩ := untouched (Q := Q) nd (by rw [List.length_finRange]; omega)
  obtain ⟨j, _, mj⟩ := untouched (Q := i :: Q) nd
    (by rw [List.length_cons, List.length_finRange]; exact short)
  rw [List.mem_cons, not_or] at mj
  exact ⟨i, j, mi, mj.2, Ne.symm mj.1⟩

theorem hard_lower (has : ∃ x, Feasible c R x)
    (hard : ∀ Q, ∃ z, Hard c R f Q z) (ok : TwoBatchAtMost c R f d) :
    m - 1 ≤ d := by
  obtain ⟨Q, second⟩ := two_batch_iff.mp ok
  obtain ⟨x, hx⟩ := has
  obtain ⟨_, len, _⟩ := second x hx
  apply Nat.le_of_not_gt
  intro less
  obtain ⟨i,j,mi,mj,ij⟩ := unasked (Q := Q) (by omega)
  obtain ⟨z, difficult⟩ := hard Q
  obtain ⟨r, _, hr, _, _, rz, _⟩ := difficult i j mi mj ij
  obtain ⟨S, budget, works⟩ := second r hr
  obtain ⟨a,b,ma,mb,ab⟩ := unasked (Q := Q ++ S) (by rw [List.length_append]; omega)
  rw [List.mem_append, not_or] at ma mb
  obtain ⟨y, w, hy, hw, flip, yz, off⟩ := difficult a b ma.1 mb.1 ab
  have same {L : List (Fin m)} (na : a ∉ L) (nb : b ∉ L) : Agree L y w :=
    fun k hk => off k (fun e => na (e ▸ hk)) (fun e => nb (e ▸ hk))
  have yr := yz.trans rz.symm
  exact flip (works y w hy hw yr ((same ma.1 mb.1).symm.trans yr) (same ma.2 mb.2))

theorem fixed_all_except (c : Row m) (R : Nat) (f : Row m → Bool) (e : Fin m) :
    Sufficient c R f ((List.finRange m).erase e) := by
  apply sufficient_iff_covers.mpr
  rintro i j ⟨_, _, _, _, tr, _⟩
  by_cases ie : i = e
  · have je : j ≠ e := fun h => tr.distinct (ie.trans h.symm)
    exact .inr ((List.mem_erase_of_ne je).mpr (List.mem_finRange j))
  exact .inl ((List.mem_erase_of_ne ie).mpr (List.mem_finRange i))

theorem hard_minima (e : Fin m) (has : ∃ x, Feasible c R x)
    (hard : ∀ Q, ∃ z, Hard c R f Q z) :
    TwoBatchMinimum c R f (m - 1) ∧ Minimum c R f (m - 1) := by
  have works := fixed_all_except c R f e
  have len : ((List.finRange m).erase e).length = m - 1 := by
    rw [List.length_erase_of_mem (List.mem_finRange e), List.length_finRange]
  have upper := two_batch_of_sufficient works
  rw [len] at upper
  exact ⟨⟨upper, fun _ => hard_lower has hard⟩,
    fun _ h => hard_lower has hard (two_batch_of_sufficient h), _, works, len⟩

#print axioms hard_lower
#print axioms hard_minima

end Transfers.BatchSharp
