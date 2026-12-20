import BatchBuild

/-!
# Consequences used after the two mass inequalities

Keep the four conclusions on normalized configurations together. The
remaining geometric arguments only need these statements.
-/

namespace Transfers.Batch

variable {m : Nat} {c x y z w : Row m} {R d A t : Nat} {u v : Int}
variable {E L : List (Fin m)} {p i j a b h : Fin m}

variable {a' b' h' : Fin m} {A' t' : Nat}

structure Bounds (c : Row m) (R : Nat) (u v : Int)
    (E : List (Fin m)) (p : Fin m) (L : List (Fin m)) : Prop where
  k_le_t : ∀ {a b h A t}, Normal c R u v E p L a b h A t → K c v b h ≤ t
  j_le_k : ∀ {a b h A t}, Normal c R u v E p L a b h A t → J R u ≤ K c v b h
  fixed : ∀ {a b h b' h' A t}, Normal c R u v E p L a b h A t →
    Normal c R u v E p L a b' h' A t → SamePair b h b' h'
  mobile : ∀ {a a' b h b' h' A t}, Normal c R u v E p L a b h A t →
    Normal c R u v E p L a' b' h' A t → A ≤ t + 1 → SamePair b h b' h'

theorem Bounds.j_le_t (bounds : Bounds c R u v E p L) (n : Normal c R u v E p L a b h A t) :
    J R u ≤ t := Nat.le_trans (bounds.j_le_k n) (bounds.k_le_t n)

theorem Bounds.relocate (bounds : Bounds c R u v E p L)
    (s : Setup c R d u v E p L) (n : Normal c R u v E p L a b h A t)
    (ha : a' ∈ E) (hb : b' ∈ E) (hh : h' ∈ E)
    (ab : a' ≠ b') (ah : a' ≠ h') (bh : b' ≠ h')
    (fit : A ≤ c a') (vc : v < (↑(c b' + c h') : Int)) :
    Normal c R u v E p L a' b' h' A t := by
  have sh : Shape c u E p a' b' h' A t :=
    ⟨ha, hb, hh, ab, ah, bh, n.pos, n.order, n.cap, fit, n.room⟩
  apply sh.normal s (n.j_eq s) vc
  have := n.h_pos s
  have eq := sh.len s
  have := s.three
  have mul := Nat.mul_le_mul_right t (show 1 ≤ (rest E a' b' h').length by omega)
  rw [Nat.one_mul] at mul
  have := bounds.j_le_t n
  omega

/-- Once J ≤ t, only the capacity sum is needed to test a new witness
    pair away from the same companion. -/
theorem Bounds.unique (bounds : Bounds c R u v E p L)
    (s : Setup c R d u v E p L) (n : Normal c R u v E p L a b h A t)
    (hb : b' ∈ E) (hh : h' ∈ E) (ab : a ≠ b') (ah : a ≠ h') (bh : b' ≠ h')
    (vc : v < (↑(c b' + c h') : Int)) :
    SamePair b h b' h' :=
  bounds.fixed n (bounds.relocate s n n.ha hb hh ab ah bh n.fit vc)

#print axioms Bounds.relocate
#print axioms Bounds.unique

end Transfers.Batch
