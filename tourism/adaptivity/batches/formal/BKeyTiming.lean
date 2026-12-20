import BKeySplit

/-!
# Timing of the last two questions

With no external observation, the adversary chooses x and may resplit
the witness later. With a single external observation on the witness,
it chooses y and uses the other witness position to receive a unit.
-/

namespace Transfers.Batch.Key

variable {m : Nat} {c x y z : Row m} {R d A t : Nat} {u v : Int}
variable {E L V : List (Fin m)} {a b h p w w' l : Fin m}

theorem Ends.extra_pair (s : Setup c R d u v E p L)
    (n : Normal c R u v E p L a b h A t)
    (e : Ends c z R u V a w w' l A t x y)
    (ma : t + 1 < A → a ∉ V) (mb : b ∉ V) (mh : h ∉ V)
    (fb : z b ≤ t) (fh : z h ≤ t)
    (low : t + 1 ≤ z b + z h) (high : z b + z h ≤ K c v b h) :
    Extension c R (vote c u v) V (if A ≤ t + 1 then 1 else 2) x y := by
  obtain ⟨xb, yb⟩ := e.off b mb
  obtain ⟨xh, yh⟩ := e.off h mh
  have yes := pair_test n e.hy e.pass (by omega)
  have lo : t + 1 ≤ x b + x h := by omega
  have hi : x b + x h ≤ K c v b h := by omega
  obtain ⟨r, sp⟩ := e.resplit s n mb mh lo hi
  have missing (Q : List (Fin m)) (bm : b ∉ Q) (hm : h ∉ Q) :
      Need c R (vote c u v) Q x 1 :=
    need_one e.hx sp.hr (opposite e.fail sp.yes) fun k hk => (sp.agree bm hm k hk).symm
  refine ⟨e.hx, e.hy, opposite e.fail yes, ?_⟩
  intro Q len
  cases Q with
  | nil =>
    refine ⟨x, .inl rfl, ?_⟩
    simp only [List.append_nil, List.length_nil, Nat.sub_zero]
    split
    · exact missing V mb mh
    next big =>
      have large : t + 1 < A := by omega
      apply need_two b
      intro i
      by_cases ib : i = b
      · subst i
        exact e.flex s n mb mh lo hi large (ma large)
      by_cases ih : i = h
      · subst i
        exact e.flex s n.swap mh mb (by omega)
          (by rw [k_switch]; omega) large (ma large)
      exact ⟨r, x, sp.hr, e.hx, (opposite e.fail sp.yes).symm, sp.agree mb mh,
        fun _ _ => rfl, sp.off i ib ih⟩
  | cons i Q =>
    rw [List.length_cons] at len
    split at len
    · omega
    next big =>
      have large : t + 1 < A := by omega
      have empty := List.eq_nil_of_length_eq_zero (show Q.length = 0 by omega)
      subst Q
      rw [ite_eq_right big]
      by_cases ib : i = b
      · subst i
        refine ⟨y, .inr rfl, ?_⟩
        exact e.need s n.swap yes large (by omega) (by simp [ma large, n.ab])
          (by simp [mh, n.bh.symm])
      by_cases ih : i = h
      · subst i
        refine ⟨y, .inr rfl, ?_⟩
        exact e.need s n yes large (by omega) (by simp [ma large, n.ah])
          (by simp [mb, n.bh])
      exact ⟨x, .inl rfl, missing _ (by simp [mb, Ne.symm ib]) (by simp [mh, Ne.symm ih])⟩

#print axioms Ends.extra_pair

end Transfers.Batch.Key
