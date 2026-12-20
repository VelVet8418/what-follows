import BatchPair

/-!
# Returning to the original changing transfer

The normal configuration provides numerical bounds. For decisions on
a given transcript, it is the original row z that supplies the fixed
entries. Retain its companion, even if the normalization moved it.
-/

namespace Transfers.Batch

variable {m : Nat} {c x y z w : Row m} {R d A t : Nat} {u v : Int}
variable {E L : List (Fin m)} {p i j a b h : Fin m}

variable {g l r : Fin m}

structure Origin (c : Row m) (R : Nat) (u v : Int)
    (E : List (Fin m)) (p : Fin m) (L : List (Fin m))
    (b h : Fin m) (z : Row m) (j a g : Fin m) : Prop where
  jump : Jump c R u E z p j a
  hj : j ∈ L
  normal : Normal c R u v E p L g b h (max (z a) (z p)) (min (z a) (z p))
  kept : a ∈ E → a ≠ b → a ≠ h → g = a
  witness : z b + z h ≤ K c v b h

theorem subtotal_le (nd : E.Nodup) (x : Row m) : (E.map x).sum ≤ total x := by
  rw [total_eq_partial_add nd x]
  omega

theorem total_supported (nd : E.Nodup) (off : ∀ i, i ∉ E → x i = 0) :
    total x = (E.map x).sum := by
  rw [total_eq_partial_add nd]
  have zero (i) (hi : i ∈ (List.finRange m).filter (fun k => !decide (k ∈ E))) :
      x i = 0 := off i (by simpa using hi)
  rw [List.map_congr_left (g := fun _ => 0) zero]
  simp [List.map_const', List.sum_replicate_nat]

namespace Origin

variable (o : Origin c R u v E p L b h z j a g)
  (s : Setup c R d u v E p L) (laws : Laws c R u v E p L)
include o s

theorem total_eq : R = z a + (z p + 1) + J R u := by
  have := o.normal.j_eq s
  omega

include laws

/-- If a second witness could contain the original companion, make its
    other entry zero, on a new table with the same first-row peak. -/
private theorem overlap_table (hr : r ∈ E) (ar : a ≠ r) :
    ∃ x, Jump c R u E x p j a ∧ x r = 0 ∧ x a = z a := by
  obtain ⟨q, hq, miss⟩ := untouched (Q := [a,r]) s.nd
    (by simp; have := s.len; have := s.three; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at miss
  have aj := o.jump.aj
  have ap := o.jump.ai
  have jp := o.jump.ij.symm
  have qj : q ≠ j := fun e => o.jump.mj (e ▸ hq)
  have rj : r ≠ j := fun e => o.jump.mj (e ▸ hr)
  let x : Row m := fun k =>
    if k = a then z a else if k = p then z p else
      if k = j then 1 else if k = q then J R u else 0
  have xa : x a = z a := by simp [x]
  have xp : x p = z p := by simp [x, ap.symm]
  have xj : x j = 1 := by simp [x, aj.symm, jp]
  have xq : x q = J R u := by simp [x, miss.1, s.ep hq, qj]
  have xr : x r = 0 := by simp [x, ar.symm, s.ep hr, rj, Ne.symm miss.2]
  have small := o.jump.small j jp aj.symm
  have pos := o.jump.pos
  have room := o.jump.room
  have bound := laws.toBounds.j_le_t o.normal
  have hx : Feasible c R x := by
    constructor
    · intro k
      by_cases ka : k = a
      · rw [ka, xa]
        exact o.jump.hz.1 a
      by_cases kp : k = p
      · rw [kp, xp]
        exact o.jump.hz.1 p
      by_cases kj : k = j
      · rw [kj, xj]
        exact s.pos j
      by_cases kq : k = q
      · rw [kq, xq]
        have := s.high q hq
        omega
      simp [x, ka, kp, kj, kq]
    · have nd : [a,p,j,q].Nodup := by
        simp [ap, aj, Ne.symm miss.1, jp.symm, (s.ep hq).symm, qj.symm]
      rw [total_supported (x := x) nd (by
        intro k hk
        simp at hk
        simp [x, hk])]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, xa, xp, xj, xq]
      have := o.total_eq s
      omega
  refine ⟨x, ⟨hx, o.jump.mi, o.jump.mj, o.jump.ij, ap, aj, by omega, by omega,
    by rw [xp, xa]; exact o.jump.cap, ?_⟩, xr, xa⟩
  intro k kp ka
  rw [xp, xa]
  simp only [x, ka, kp, ite_false]
  split
  · omega
  · split <;> omega

private theorem no_overlap_inside (ha : a ∈ E) (ab : a ≠ b) (ah : a ≠ h)
    (hr : r ∈ E) (ar : a ≠ r) :
    ¬ v < (↑(other c z a + c r) : Int) := by
  intro capacity
  obtain ⟨x, jump, xr, xa⟩ := o.overlap_table s laws hr ar
  have pass : v < (↑(other c x a + other c x r) : Int) := by
    simpa [other, xa, xr] using capacity
  obtain ⟨g', n'⟩ := laws.overlap (.inl ⟨rfl, o.hj⟩) jump ha hr ar xr pass
  exact (laws.common o.normal n').left.elim ab ah

theorem no_overlap (ha : a ∈ E) (ab : a ≠ b) (ah : a ≠ h) (ar : a ≠ r) :
    ¬ v < (↑(other c z a + c r) : Int) := by
  by_cases hr : r ∈ E
  · exact o.no_overlap_inside s laws ha ab ah hr ar
  have := s.dom b o.normal.hb r hr
  have := o.no_overlap_inside s laws ha ab ah o.normal.hb ab
  omega

/-- Holding the original companion at its observed value rules out
    even a second witness using this companion. -/
theorem needed_fixed (ha : a ∈ E) (ab : a ≠ b) (ah : a ≠ h)
    (hx : Feasible c R x) (xa : x a = z a) (pass : Above (other c x) v) :
    x b + x h ≤ K c v b h := by
  obtain ⟨k, r, kr, big⟩ := pass
  have ak : a ≠ k := by
    intro eq
    subst k
    have := o.no_overlap s laws ha ab ah kr
    unfold other at big this
    omega
  have ar : a ≠ r := by
    intro eq
    subst r
    have := o.no_overlap s laws ha ab ah kr.symm
    unfold other at big this
    omega
  have cap : v < (↑(c k + c r) : Int) := by unfold other at big; omega
  have same := o.kept ha ab ah
  have pair := laws.toBounds.unique_away s o.normal
    (show g ≠ k by rw [same]; exact ak) (show g ≠ r by rw [same]; exact ar) kr cap
  rw [pair.sum] at big
  exact (pair_pass_iff hx o.normal.k_eq).mp big

end Origin

#print axioms Origin.no_overlap
#print axioms Origin.needed_fixed

end Transfers.Batch
