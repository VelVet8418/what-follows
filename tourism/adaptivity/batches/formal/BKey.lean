import BKeyBound
import Parts

/-!
# Uniqueness of the witness at fixed parameters

Two different pairs sharing b would permit a zero at either remaining
candidate. The active list would then force one question too many.
Consequently the two witness capacities strictly exceed every eligible
outside capacity. This comparison also gives uniqueness when the
companion may move between different normal configurations.
-/

namespace Transfers.Batch

variable {m : Nat} {c : Row m} {R d A t : Nat} {u v : Int}
variable {E L : List (Fin m)} {a a' b b' h h' p k : Fin m}

namespace Key

theorem shared_bad (s : Setup c R d u v E p L)
    (n : Normal c R u v E p L a b h A t)
    (n' : Normal c R u v E p L a b h' A t) (diff : h ≠ h') : False := by
  let r := J R u + 1 - ((rest E a b h).length * t + H c L t)
  have len : (rest E a b h').length = (rest E a b h).length := by
    have := n.len s
    have := n'.len s
    omega
  have bound := n.bound s
  have bound' := n'.bound s
  rw [len] at bound'
  have left : r ≤ K c v b h := by unfold r; omega
  have right : r ≤ K c v b h' := by unfold r; omega
  have small := Nat.le_trans left (k_le_t s n)
  have := n.h_pos s
  obtain ⟨_, lay, rb, zero⟩ := n.toShape.layout s (B := r) (C := 0)
    (n.j_eq s) n.v_lt small (Nat.zero_le _) left (by unfold r; omega) (by unfold r; omega)
  have free : h' ∈ rest E a b h :=
    (mem_rest s.nd).mpr ⟨n'.hh, n'.ah.symm, n'.bh.symm, diff.symm⟩
  apply enlarged_bad s n lay (held := true) (w := h) (w' := h')
    (fun _ => ⟨diff, List.mem_cons_self, List.mem_cons_of_mem _ free, zero⟩) (by simp)
  intro y hy up yb _ marked
  rcases marked.resolve_left diff with hz | hz
  · exact pair_test n hy up (by omega)
  · exact pair_test n' hy up (by omega)

/-- Replacing a witness by a pair of no smaller capacity does not reduce
    the available mass. All other numerical conditions belong to Shape. -/
theorem replace (s : Setup c R d u v E p L)
    (n : Normal c R u v E p L a b h A t)
    (sh : Shape c u E p a' b' h' A t)
    (le : c b + c h ≤ c b' + c h') : Normal c R u v E p L a' b' h' A t := by
  have len : (rest E a' b' h').length = (rest E a b h).length := by
    have := n.len s
    have := sh.len s
    omega
  have vc : v < (↑(c b' + c h') : Int) := by have := n.v_lt; omega
  apply sh.normal s (n.j_eq s) vc
  rw [len]
  have := n.bound s
  have := n.k_eq
  have := k_exact vc
  omega

private theorem lower (s : Setup c R d u v E p L)
    (n : Normal c R u v E p L a b h A t)
    (hk : k ∈ E) (ka : k ≠ a) (kb : k ≠ b) (kh : k ≠ h) : c k < c h := by
  apply Nat.lt_of_not_le
  intro bigger
  have sh : Shape c u E p a b k A t :=
    ⟨n.ha, n.hb, hk, n.ab, ka.symm, kb.symm, n.pos, n.order, n.cap, n.fit, n.room⟩
  exact shared_bad s n (replace s n sh (by omega)) kh.symm

def Dominates (c : Row m) (allowed : Fin m → Prop) (b h : Fin m) : Prop :=
  ∀ k, allowed k → k ≠ b → k ≠ h → c k < c b ∧ c k < c h

theorem fixed_dom (s : Setup c R d u v E p L)
    (n : Normal c R u v E p L a b h A t) :
    Dominates c (fun k => k ∈ E ∧ k ≠ a) b h :=
  fun _ hk kb kh => ⟨lower s n.swap hk.1 hk.2 kh kb, lower s n hk.1 hk.2 kb kh⟩

theorem mobile_dom (s : Setup c R d u v E p L)
    (n : Normal c R u v E p L a b h A t) (mobile : A ≤ t + 1) :
    Dominates c (fun k => k ∈ E) b h := by
  intro k hk kb kh
  have size : [k,b,h].length < E.length := by
    have := s.three
    simp [s.len]
    omega
  obtain ⟨a', ha', away⟩ := untouched s.nd size
  simp at away
  have fit := Nat.le_trans mobile (Nat.le_trans n.room (s.high _ ha'))
  have sh : Shape c u E p a' b h A t :=
    ⟨ha', n.hb, n.hh, away.2.1, away.2.2, n.bh, n.pos, n.order, n.cap, fit, n.room⟩
  exact fixed_dom s (replace s n sh (Nat.le_refl _)) k ⟨hk, Ne.symm away.1⟩ kb kh

variable {allowed : Fin m → Prop}

private theorem dom_member (dom : Dominates c allowed b h)
    (dom' : Dominates c allowed b' h')
    (fb : allowed b) (fh : allowed h) (fb' : allowed b') (bh : b ≠ h) :
    b' = b ∨ b' = h := by
  apply Classical.byContradiction
  intro bad
  have bb : b' ≠ b := fun e => bad (.inl e)
  have hh : b' ≠ h := fun e => bad (.inr e)
  have lo := dom b' fb' bb hh
  by_cases eq : b = h'
  · have := dom' h fh hh.symm (fun e => bh (eq.trans e.symm))
    omega
  have := dom' b fb bb.symm eq
  omega

theorem dom_unique (dom : Dominates c allowed b h)
    (dom' : Dominates c allowed b' h') (fb : allowed b) (fh : allowed h)
    (fb' : allowed b') (fh' : allowed h') (bh : b ≠ h) (bh' : b' ≠ h') :
    SamePair b h b' h' := by
  have first := dom_member dom dom' fb fh fb' bh
  have rev : Dominates c allowed h' b' := fun k e hk bk => (dom' k e bk hk).symm
  have second := dom_member dom rev fb fh fh' bh
  rcases first with e | e
  · exact .inl ⟨e, second.resolve_left (fun f => bh' (e.trans f.symm))⟩
  · exact .inr ⟨e, second.resolve_right (fun f => bh' (e.trans f.symm))⟩

end Key

theorem fixed_unique (s : Setup c R d u v E p L)
    (n : Normal c R u v E p L a b h A t)
    (n' : Normal c R u v E p L a b' h' A t) : SamePair b h b' h' :=
  Key.dom_unique (Key.fixed_dom s n) (Key.fixed_dom s n')
    ⟨n.hb, n.ab.symm⟩ ⟨n.hh, n.ah.symm⟩ ⟨n'.hb, n'.ab.symm⟩ ⟨n'.hh, n'.ah.symm⟩ n.bh n'.bh

theorem mobile_unique (s : Setup c R d u v E p L)
    (n : Normal c R u v E p L a b h A t)
    (n' : Normal c R u v E p L a' b' h' A t)
    (mobile : A ≤ t + 1) : SamePair b h b' h' :=
  Key.dom_unique (Key.mobile_dom s n mobile) (Key.mobile_dom s n' mobile)
    n.hb n.hh n'.hb n'.hh n.bh n'.bh

#print axioms k_le_t
#print axioms fixed_unique
#print axioms mobile_unique

end Transfers.Batch
