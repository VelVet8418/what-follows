import BatchBranch

/-!
# Orienting every change using the same row

A normal configuration leaves more than c p units above the second-row
threshold. A reversed normal configuration would leave fewer than c p.
-/

namespace Transfers.Batch

variable {m : Nat} {c x y z w : Row m} {R d A t : Nat} {u v : Int}
variable {E L : List (Fin m)} {p i j a b h : Fin m}

structure Change (c : Row m) (R : Nat) (u v : Int) (p : Fin m) (L : List (Fin m))
    (z w : Row m) (i j : Fin m) : Prop where
  bd : Boundary p L i j
  hz : Feasible c R z
  hw : Feasible c R w
  tr : Transfer j i z w
  fail : ¬ Pass c u v z
  pass : Pass c u v w

theorem Change.reverse (ch : Change c R u v p L z w i j) :
    Change c (total c - R) v u p L (other c z) (other c w) j i := by
  refine ⟨ch.bd.swap, other_feasible ch.hz, other_feasible ch.hw,
    comp_transfer ch.tr ch.hz ch.hw, ?_, ?_⟩
  · rw [Pass, other_other ch.hz]
    exact fun h => ch.fail ⟨h.2, h.1⟩
  · rw [Pass, other_other ch.hw]
    exact ⟨ch.pass.2, ch.pass.1⟩

theorem Change.first (ch : Change c R u v p L z w i j)
    (s : Setup c R d u v E p L) (laws : Laws c R u v E p L)
    (fail : ¬ Above z u) : ∃ a b h A t, Normal c R u v E p L a b h A t := by
  obtain ⟨a, jump⟩ := jump_at_cap s ch.bd ch.hz ch.hw ch.tr fail ch.pass.1
  obtain ⟨g, b, h, n, _⟩ := laws.normalize ch.bd jump ch.hw ch.tr ch.pass
  exact ⟨g, b, h, _, _, n⟩

theorem Normal.excess (n : Normal c R u v E p L a b h A t)
    (s : Setup c R d u v E p L) (bounds : Bounds c R u v E p L) :
    c p + 1 ≤ J (total c - R) v := by
  obtain ⟨g, hg, ga, gb, gh⟩ := n.fresh s
  have hm := (mem_rest s.nd).mpr ⟨hg, ga, gb, gh⟩
  have gm : c p ≤ ((rest E a b h).map c).sum :=
    Nat.le_trans (s.high g hg) (cell_le_mass c hm)
  have lm : 1 ≤ (L.map c).sum :=
    Nat.le_trans (s.pos _) (cell_le_mass c (List.getLast_mem s.tail))
  have := n.total_eq s c
  have := n.j_eq s
  have := n.k_eq
  have := bounds.j_le_k n
  have := n.fit
  have := n.room
  unfold J
  omega

theorem Normal.critical (n : Normal c R u v E p L a b h A t)
    (s : Setup c R d u v E p L) (bounds : Bounds c R u v E p L)
    (rev : Laws c (total c - R) v u E p L)
    (ch : Change c R u v p L z w i j) : ¬ Above z u := by
  intro pass
  have fail : ¬ Above (other c z) v := fun h => ch.fail ⟨pass, h⟩
  obtain ⟨a', b', h', A', t', opposite⟩ := ch.reverse.first (s.reverse ch.hz) rev fail
  have := rev.toBounds.j_le_t opposite
  have := opposite.room
  have := n.excess s bounds
  omega

/-- Recover the original companion and replies. In particular the
    second-row pair must have worked before normalization. -/
theorem Normal.origin (n : Normal c R u v E p L a b h A t)
    (s : Setup c R d u v E p L) (laws : Laws c R u v E p L)
    (rev : Laws c (total c - R) v u E p L)
    (ch : Change c R u v p L z w i j) :
    ∃ a' g, Origin c R u v E p L b h z j a' g := by
  have fail := n.critical s laws.toBounds rev ch
  obtain ⟨a', jump⟩ := jump_at_cap s ch.bd ch.hz ch.hw ch.tr fail ch.pass.1
  obtain ⟨g, b', h', normal, pass, keep, _⟩ :=
    laws.normalize ch.bd jump ch.hw ch.tr ch.pass
  obtain ⟨ip, hj⟩ : i = p ∧ j ∈ L := by
    rcases ch.bd with ok | ⟨_, hi⟩
    · exact ok
    · have := jump.room
      have := laws.tail normal i hi
      omega
  subst i
  have same := laws.common n normal
  have pair : z b + z h ≤ K c v b h := by
    rw [same.sum] at pass
    exact (pair_pass_iff ch.hz n.k_eq).mp pass
  rcases same with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨a', g, jump, hj, normal, keep, pair⟩
  · exact ⟨a', g, jump, hj, normal.swap, fun ha ab ah => keep ha ah ab, pair⟩

#print axioms Normal.excess
#print axioms Normal.critical
#print axioms Normal.origin

end Transfers.Batch
