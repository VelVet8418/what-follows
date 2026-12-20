import BatchFacts

/-!
# Exceeding the allowance of the second witness

Two first-row entries have values A and t+1. Their places can depend on
the order of the questions. A companion larger than t+1 stays at a.
If the second witness uses too much first-row mass and a tail position
has spare room, no other second-row witness can save the decision.

The proof uses the consequence of normalization and uniqueness recorded
in Rigid. It is applied to the transfer with recipient p after moving
the t+1 entry there if necessary.
-/

namespace Transfers.Batch.Delta

variable {m : Nat} {c x y : Row m} {R d A t : Nat} {u v : Int}
  {p a b h e f j : Fin m} {E L : List (Fin m)}

/-- The companion e and the raised position f. The values can tie
without identifying the two positions. -/
structure Roles (E : List (Fin m)) (p a b h : Fin m) (A t : Nat)
    (x : Row m) (e f : Fin m) : Prop where
  em : e ∈ p :: E
  fm : f ∈ p :: E
  eb : e ≠ b
  eh : e ≠ h
  fb : f ≠ b
  fh : f ≠ h
  ef : e ≠ f
  fixed : t + 1 < A → e = a
  xe : x e = A
  xf : x f = t + 1
  small : ∀ k, k ≠ e → k ≠ f → x k ≤ t

/-- Every such boundary transfer has the original second-row witness
already at its failing endpoint. -/
def Rigid (c : Row m) (R : Nat) (u v : Int) (E : List (Fin m)) (p : Fin m)
    (L : List (Fin m)) (a b h : Fin m) (A t : Nat) : Prop :=
  ∀ {z w : Row m} {r j : Fin m}, r ∈ E → j ∈ L → (t + 1 < A → r = a) →
    Jump c R u E z p j r → z p = t → z r = A →
    Feasible c R w → Transfer j p z w → Pass c u v w →
    v < (↑(other c z b + other c z h) : Int)

/-- A column in the prefix together with p cannot be in the tail. -/
theorem separated (s : Setup c R d u v E p L) (em : e ∈ p :: E) (jl : j ∈ L) :
    e ≠ j := by
  intro eq
  subst e
  exact (List.mem_cons.mp em).elim (s.lp jl) (s.outside jl)

private theorem at_boundary (s : Setup c R d u v E p L)
    (n : Normal c R u v E p L a b h A t) (rigid : Rigid c R u v E p L a b h A t)
    (hx : Feasible c R x) (roles : Roles E p a b h A t x e p)
    (over : K c v b h < x b + x h) (jl : j ∈ L) (space : x j < min (c j) t) :
    ¬ Above (other c x) v := by
  intro second
  have he := (List.mem_cons.mp roles.em).resolve_left roles.ef
  have pj := (s.lp jl).symm
  have ej := separated s roles.em jl
  have pass : Pass c u v x := by
    refine ⟨⟨e, p, roles.ef, ?_⟩, second⟩
    rw [roles.xe, roles.xf]
    have := n.cap
    omega
  obtain ⟨z, hz, mv⟩ := move_unit hx pj (by rw [roles.xf]; omega) (by omega)
  have zp : z p = t := by have := mv.loss; have := roles.xf; omega
  have ze : z e = A := (mv.off e roles.ef ej).symm.trans roles.xe
  have jump : Jump c R u E z p j e := by
    refine ⟨hz, s.mp, s.outside jl, pj, roles.ef, ej, ?_, ?_, ?_, ?_⟩
    · rw [mv.gain]
      omega
    · rw [zp]
      exact n.room
    · rw [zp, ze, Nat.add_comm]
      exact n.cap
    · intro k kp ke
      rw [zp, ze, Nat.min_eq_left n.order]
      by_cases kj : k = j
      · rw [kj, mv.gain]
        omega
      rw [← mv.off k kp kj]
      exact roles.small k ke kp
  have rev : Transfer j p z x :=
    ⟨pj.symm, mv.gain, mv.loss, fun k kj kp => (mv.off k kp kj).symm⟩
  have found := rigid he jl roles.fixed jump zp ze hx rev pass
  have low := (pair_pass_iff hz n.k_eq).mp found
  rw [← mv.off b (s.ep n.hb) (separated s (List.mem_cons_of_mem p n.hb) jl),
    ← mv.off h (s.ep n.hh) (separated s (List.mem_cons_of_mem p n.hh) jl)] at low
  exact Nat.not_le_of_lt over low

/-- Placing the larger first-row entry at the smaller capacity preserves
every passing second-row test. A pair using both positions keeps its sum.
A pair using only p can use f instead. -/
private theorem preserve_second (hx : Feasible c R x) (pf : p ≠ f) (order : c p ≤ c f)
    (values : x p ≤ x f) (fit : x f ≤ c p) (yp : y p = x f) (yf : y f = x p)
    (off : ∀ k, k ≠ p → k ≠ f → y k = x k) :
    Above (other c x) v → Above (other c y) v := by
  have both : other c y p + other c y f = other c x p + other c x f := by
    have := hx.1 p
    have := hx.1 f
    unfold other
    omega
  have better : other c x p ≤ other c y f := by unfold other; omega
  have rest (k) (kp : k ≠ p) : other c x k ≤ other c y k := by
    by_cases kf : k = f
    · subst k
      unfold other
      omega
    unfold other
    rw [off k kp kf]
    exact Nat.le_refl _
  have useP (k) (kp : k ≠ p) (big : v < (↑(other c x p + other c x k) : Int)) :
      Above (other c y) v := by
    by_cases kf : k = f
    · subst k
      exact ⟨p, f, pf, by rw [both]; exact big⟩
    have := rest k kp
    exact ⟨f, k, Ne.symm kf, by omega⟩
  rintro ⟨i, j, ij, big⟩
  by_cases ip : i = p
  · subst i
    exact useP j ij.symm big
  by_cases jp : j = p
  · subst j
    exact useP i ip (by rw [Nat.add_comm]; exact big)
  have := rest i ip
  have := rest j jp
  exact ⟨i, j, ij, by omega⟩

/-- This criterion applies to every placement allowed by the schedule. -/
theorem reject (s : Setup c R d u v E p L) (n : Normal c R u v E p L a b h A t)
    (rigid : Rigid c R u v E p L a b h A t) (hx : Feasible c R x)
    (roles : Roles E p a b h A t x e f) (over : K c v b h < x b + x h)
    (jl : j ∈ L) (space : x j < min (c j) t) :
    ¬ Above (other c x) v := by
  by_cases fp : f = p
  · subst f
    exact at_boundary s n rigid hx roles over jl space
  intro pass
  have fe := (List.mem_cons.mp roles.fm).resolve_left fp
  have order := s.high f fe
  have pinned (big : t + 1 < A) : e ≠ p := by
    rw [roles.fixed big]
    exact s.ep n.ha
  have xp : x p ≤ x f := by
    rw [roles.xf]
    by_cases ep : e = p
    · rw [← ep, roles.xe]
      exact Nat.le_of_not_lt fun big => pinned big ep
    have := roles.small p (Ne.symm ep) (Ne.symm fp)
    omega
  have cap : x f ≤ c p := by rw [roles.xf]; exact n.room
  obtain ⟨y, hy, yp, yf, off⟩ := fill_pair (B := [p, f]) (r := x)
    (s := x f) (t := x p) hx (by simp [Ne.symm fp]) (List.Perm.refl _)
    (fun _ _ => rfl) (by simp) cap (Nat.le_trans (hx.1 p) order) (by simp [Nat.add_comm])
  have second := preserve_second hx (Ne.symm fp) order xp cap yp yf off pass
  have more : K c v b h < y b + y h := by
    rw [off b (s.ep n.hb) roles.fb.symm, off h (s.ep n.hh) roles.fh.symm]
    exact over
  have room : y j < min (c j) t := by
    rw [off j (s.lp jl) (separated s roles.fm jl).symm]
    exact space
  have pf := yp.trans roles.xf
  by_cases ep : e = p
  · subst e
    have new : Roles E p a b h A t y f p := by
      refine ⟨roles.fm, roles.em, roles.fb, roles.fh, roles.eb, roles.eh, fp,
        fun big => False.elim (pinned big rfl), yf.trans roles.xe, pf, ?_⟩
      intro k kf kp
      rw [off k kp kf]
      exact roles.small k kp kf
    exact at_boundary s n rigid hy new more jl room second
  have new : Roles E p a b h A t y e p := by
    refine ⟨roles.em, List.mem_cons_self, roles.eb, roles.eh, (s.ep n.hb).symm,
      (s.ep n.hh).symm, ep, roles.fixed, (off e ep roles.ef).trans roles.xe, pf, ?_⟩
    intro k ke kp
    by_cases kf : k = f
    · rw [kf, yf]
      exact roles.small p (Ne.symm ep) (Ne.symm fp)
    rw [off k kp kf]
    exact roles.small k ke kf
  exact at_boundary s n rigid hy new more jl room second

#print axioms reject

end Transfers.Batch.Delta
