import BKeyStart

/-!
# The extra question when the companion is large

A hidden unit transfer from the companion to a small position forces
the first row below threshold. This uses a bound on all other entries of
the chosen passing completion, including those outside the queried list.
-/

namespace Transfers.Batch.Key

variable {m : Nat} {c x y z : Row m} {R d A t : Nat} {u v : Int}
variable {E L V X Q : List (Fin m)} {a j b h p w w' l i : Fin m}

theorem opposite (no : ¬ Above x u) (yes : Pass c u v y) :
    vote c u v x ≠ vote c u v y :=
  fun e => no (vote_true.mp (e.trans (vote_true.mpr yes))).1

theorem pair_test (n : Normal c R u v E p L a b h A t)
    (hy : Feasible c R y) (up : Above y u) (sum : y b + y h ≤ K c v b h) :
    Pass c u v y :=
  ⟨up, b, h, n.bh, (pair_pass_iff hy n.k_eq).mpr sum⟩

theorem outside_zone (s : Setup c R d u v E p L) (hj : j ∈ L)
    (hi : i ∈ E) (ma : A ≤ t + 1 → i ≠ a) (miss : i ∉ X) :
    i ∉ zone a j p X A t := by
  intro inside
  rcases mem_zone.mp inside with ⟨sm, eq⟩ | rfl | rfl | mem
  · exact ma sm eq
  · exact s.outside hj hi
  · exact s.mp hi
  · exact miss mem

theorem donate (hy : Feasible c R y) (large : t + 1 < A) (cap : (↑(A + t) : Int) = u)
    (owner : y a = A) (small : ∀ k, k ≠ a → y k ≤ t + 1)
    (ai : a ≠ i) (yi : y i ≤ t) (fit : t + 1 ≤ c i) :
    ∃ z, Feasible c R z ∧ ¬ Above z u ∧ Transfer a i y z := by
  obtain ⟨z, hz, tr⟩ := move_unit hy ai (by omega) (by omega)
  have loss := tr.loss
  refine ⟨z, hz, loses (A := A - 1) (t := t + 1) a (by omega) (by omega) (by omega) ?_, tr⟩
  intro k ka
  by_cases ki : k = i
  · rw [ki, tr.gain]
    omega
  · rw [← tr.off k ka ki]
    exact small k ka

theorem Ends.need (s : Setup c R d u v E p L)
    (n : Normal c R u v E p L a b h A t)
    (e : Ends c z R u V a w w' l A t x y) (yes : Pass c u v y)
    (large : t + 1 < A) (small : y b ≤ t) (ma : a ∉ Q) (mb : b ∉ Q) :
    Need c R (vote c u v) Q y 1 := by
  have eq := e.fixed large
  subst l
  obtain ⟨z', hz', no, tr⟩ := donate e.hy large n.cap e.yl
    (fun k hk => (e.small k hk).2) n.ab small (Nat.le_trans n.room (s.high _ n.hb))
  exact need_one e.hy hz' (opposite no yes).symm (transfer_agree tr ma mb)

/-- A movable companion was counted in the active list. A large one is
    still hidden after an entirely internal history. -/
theorem Ends.extra (s : Setup c R d u v E p L)
    (n : Normal c R u v E p L a b h A t)
    (e : Ends c z R u V a w w' l A t x y) (yes : Pass c u v y)
    (small : y b ≤ t) (ma : t + 1 < A → a ∉ V) (mb : b ∉ V) :
    Extension c R (vote c u v) V (if A ≤ t + 1 then 0 else 1) x y := by
  refine ⟨e.hx, e.hy, opposite e.fail yes, ?_⟩
  intro Q len
  split at len
  · omega
  next big =>
    have large : t + 1 < A := by omega
    have empty := List.eq_nil_of_length_eq_zero (show Q.length = 0 by omega)
    subst Q
    refine ⟨y, .inr rfl, ?_⟩
    simpa [big] using e.need s n yes large small (ma large) mb

#print axioms donate
#print axioms Ends.extra

end Transfers.Batch.Key
