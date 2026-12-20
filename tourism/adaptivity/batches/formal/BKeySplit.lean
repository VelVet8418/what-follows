import BKeyExtra

/-!
# Splitting a fixed total on the witness pair

If the witness has at least t+1 units, either member can receive t+1.
This changes the decision from the failing completion even though every
entry off the witness stays fixed. The split also leaves room to receive
a unit from a large companion on the other member.
-/

namespace Transfers.Batch.Key

variable {m : Nat} {c x y z r : Row m} {R d A t : Nat} {u v : Int}
variable {E L V Q : List (Fin m)} {a b h p w w' l : Fin m}

structure Split (c x : Row m) (R : Nat) (u v : Int) (l b h : Fin m)
    (A t : Nat) (r : Row m) : Prop where
  hr : Feasible c R r
  yes : Pass c u v r
  rl : r l = A
  low : r h ≤ t
  small : ∀ k, k ≠ l → r k ≤ t + 1
  off : ∀ k, k ≠ b → k ≠ h → r k = x k

theorem Split.agree (sp : Split c x R u v l b h A t r) (mb : b ∉ Q) (mh : h ∉ Q) :
    Agree Q r x := fun k hk => sp.off k (fun e => mb (e ▸ hk)) (fun e => mh (e ▸ hk))

namespace Ends

variable (s : Setup c R d u v E p L) (n : Normal c R u v E p L a b h A t)
variable (e : Ends c z R u V a w w' l A t x y)
variable (mb : b ∉ V) (mh : h ∉ V) (lo : t + 1 ≤ x b + x h) (hi : x b + x h ≤ K c v b h)
include s n e mb mh lo hi

theorem resplit : ∃ r, Split c x R u v l b h A t r := by
  have lb : l ≠ b := fun eq => e.member.elim (fun la => n.ab (la.symm.trans eq))
    (fun hl => mb (eq ▸ hl))
  have lh : l ≠ h := fun eq => e.member.elim (fun la => n.ah (la.symm.trans eq))
    (fun hl => mh (eq ▸ hl))
  have fb := Nat.le_trans n.room (s.high _ n.hb)
  have fh := Nat.le_trans n.room (s.high _ n.hh)
  have := (e.small b lb.symm).1
  have := (e.small h lh.symm).1
  obtain ⟨r, hr, rb, rh, off⟩ := fill_pair (r := x) (t := x b + x h - (t + 1)) e.hx
    (show [b, h].Nodup by simp [n.bh]) (List.Perm.refl [b, h]) (fun _ _ => rfl)
    (by simp) fb (by omega) (by simp; omega)
  have rl := (off l lb lh).trans e.xl
  have up : Above r u := ⟨l, b, lb, by have := n.cap; omega⟩
  refine ⟨r, hr, pair_test n hr up (by omega), rl, by omega, ?_, off⟩
  intro k kl
  by_cases kb : k = b
  · exact Nat.le_of_eq ((congrArg r kb).trans rb)
  by_cases kh : k = h
  · rw [kh, rh]
    omega
  rw [off k kb kh]
  have := (e.small k kl).1
  omega

/-- Once the failing completion has been chosen, a query at b still
    admits two decisions with the same answer t+1 at b. -/
theorem flex (large : t + 1 < A) (ma : a ∉ V) :
    ∃ x' y', Feasible c R x' ∧ Feasible c R y' ∧ vote c u v x' ≠ vote c u v y' ∧
      Agree V x' x ∧ Agree V y' x ∧ x' b = y' b := by
  obtain ⟨r, sp⟩ := e.resplit s n mb mh lo hi
  have fixed := e.fixed large
  subst l
  obtain ⟨r', hr', no, tr⟩ := donate sp.hr large n.cap sp.rl sp.small n.ah sp.low
    (Nat.le_trans n.room (s.high _ n.hh))
  have agree := sp.agree mb mh
  have same := transfer_agree tr ma mh
  exact ⟨r, r', sp.hr, hr', (opposite no sp.yes).symm, agree,
    fun k hk => (same k hk).symm.trans (agree k hk), tr.off b n.ab.symm n.bh⟩

end Ends

#print axioms Ends.resplit
#print axioms Ends.flex

end Transfers.Batch.Key
