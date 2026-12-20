import BDeltaPrepare
import BDeltaMoves

/-!
# Feasibility and the selected positions of a timed reply row

A permutation recovers the two roles and the ordinary replies whether
or not the companion was movable. The tail loses exactly the amount
by which the final small reply was raised.
-/

namespace Transfers.Batch.Delta

variable {m : Nat} {c x : Row m} {R d A t : Nat} {u v : Int}
  {p a b h i j f w : Fin m} {E L P C Q : List (Fin m)}
  {g : Schedule m} {D : List Nat} {F : List (Fin m)} {φ : Timing}

private structure External (g : Schedule m) (c : Row m) (v : Int) (L : List (Fin m))
    (a b h : Fin m) (A t : Nat) (x : Row m) (j : Fin m) (φ : Timing) : Prop where
  pair : x b + x h = K c v b h
  side : j = b ∨ j = h
  zero : x j = 0
  fixed : t + 1 < A → x a = A
  fit : ∀ k ∈ L, x k ≤ min (c k) t
  sum : (L.map x).sum + φ.cost = (L.map g.base).sum
  rich : φ.cost = 0 → 0 < x g.pivot
  spare : φ.cost = 1 → x g.pivot < min (c g.pivot) t

private theorem fee_le (φ : Timing) : φ.cost ≤ 1 := by
  cases φ <;> simp [Timing.cost]

namespace Plan

variable (plan : Plan c R u v E p L a b h A t g D)
  (s : Setup c R d u v E p L) (n : Normal c R u v E p L a b h A t)
include plan s n

private theorem isolated {k : Fin m} (hk : k ∈ L ∨ k = b ∨ k = h) : k ∉ g.pool := by
  intro km
  obtain ⟨inside, kb, kh, _⟩ := plan.member s n km
  rcases hk with kl | eq | eq
  · exact separated s inside kl rfl
  · exact kb eq
  · exact kh eq

private theorem external (pair : SamePair b h i j)
    (off : ∀ k, k ∉ g.pool → x k = g.outside φ i j k) :
    External g c v L a b h A t x j φ := by
  have sides : (i = b ∨ i = h) ∧ (j = b ∨ j = h) ∧ j ≠ i := by
    rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [n.bh, n.bh.symm]
  have xi : x i = K c v b h := by
    rw [off i (plan.isolated s n (.inr sides.1))]
    simp [Schedule.outside, plan.mass]
  have xj : x j = 0 := by
    rw [off j (plan.isolated s n (.inr sides.2.1))]
    simp [Schedule.outside, sides.2.2]
  have total : x b + x h = K c v b h := by
    rcases pair with ⟨ib, jh⟩ | ⟨ih, jb⟩
    · rw [ib] at xi
      rw [jh] at xj
      rw [xi, xj, Nat.add_zero]
    · rw [ih] at xi
      rw [jb] at xj
      rw [xi, xj, Nat.zero_add]
  have elsewhere (k) (km : k ∉ g.pool) (kb : k ≠ b) (kh : k ≠ h) :
      x k = if k = g.pivot then g.base k - φ.cost else g.base k := by
    have ki : k ≠ i := fun eq => sides.1.elim (fun h => kb (eq.trans h)) (fun h => kh (eq.trans h))
    have kj : k ≠ j := fun eq =>
      sides.2.1.elim (fun h => kb (eq.trans h)) (fun h => kh (eq.trans h))
    rw [off k km]
    simp [Schedule.outside, ki, kj]
  have tail (k) (hk : k ∈ L) :
      x k = if k = g.pivot then g.base k - φ.cost else g.base k :=
    elsewhere k (plan.isolated s n (.inl hk))
      (fun e => s.disj n.hb (e ▸ hk)) (fun e => s.disj n.hh (e ▸ hk))
  have reduced : x g.pivot = g.base g.pivot - φ.cost := by
    simpa using tail g.pivot plan.tail
  have unchanged : ∀ k ∈ L.erase g.pivot, x k = g.base k := by
    intro k hk
    obtain ⟨ne, mem⟩ := s.ld.mem_erase_iff.mp hk
    simpa [ne] using tail k mem
  have pos := plan.pos
  refine ⟨total, sides.2.1, xj, ?_, ?_, ?_, ?_, ?_⟩
  · intro big
    have ne := separated s (List.mem_cons_of_mem p n.ha) plan.tail
    rw [elsewhere a (plan.fixed s n big) n.ab n.ah, ite_eq_right ne]
    exact plan.keep
  · intro k hk
    have bound := plan.fit k hk
    rw [tail k hk]
    split <;> omega
  · rw [list_mass x plan.tail, list_mass g.base plan.tail,
      List.map_congr_left unchanged, reduced]
    have := fee_le φ
    omega
  · intro free
    omega
  · intro paid
    have := plan.fit g.pivot plan.tail
    omega

omit s n in
/-- Insert the fixed companion into the pool permutation if it did
not participate in the schedule. In both cases the same original set
of positions is recovered. -/
private theorem roles_list (ext : External g c v L a b h A t x j φ)
    (last : Reserved g P C Q x φ F f w) :
    ∃ e Z, ((e :: Z) ++ [f, w]).Perm (a :: p :: rest E a b h) ∧
      (t + 1 < A → e = a) ∧ x e = A ∧ Z.map x = D := by
  have perm := last.loc
  have vals := last.vals
  rcases plan.form with ⟨mobile, pool, front⟩ | ⟨big, pool, front⟩
  · rw [pool] at perm
    rw [front] at vals
    cases F with
    | nil => simp at vals
    | cons e Z =>
      rw [List.map_cons, List.cons.injEq] at vals
      exact ⟨e, Z, perm, fun h => False.elim (Nat.not_le_of_lt h mobile), vals⟩
  · rw [pool] at perm
    exact ⟨a, F, perm.cons a, fun _ => rfl, ext.fixed big, vals.trans front⟩

theorem ready (kle : K c v b h ≤ t) (pair : SamePair b h i j)
    (off : ∀ k, k ∉ g.pool → x k = g.outside φ i j k)
    (last : Reserved g P C Q x φ F f w) :
    ∃ e, Ready c R v E p L a b h A t x e f w j g.pivot φ := by
  have ext := plan.external s n pair off
  obtain ⟨e, Z, perm, fixed, xe, vals⟩ := plan.roles_list ext last
  have nd : (a :: p :: rest E a b h).Nodup := by
    have ma : a ∉ rest E a b h := fun hm => ((mem_rest s.nd).mp hm).2.1 rfl
    have mp : p ∉ rest E a b h := fun hm => s.mp ((mem_rest s.nd).mp hm).1
    exact List.nodup_cons.mpr ⟨by simp [s.ep n.ha, ma],
      List.nodup_cons.mpr ⟨mp, rest_nd s.nd a b h⟩⟩
  obtain ⟨_, fw, dis⟩ := List.nodup_append.mp (perm.nodup_iff.mpr nd)
  have ef : e ≠ f := dis e List.mem_cons_self f (by simp)
  have we : w ≠ e := Ne.symm (dis e List.mem_cons_self w (by simp))
  have wf : w ≠ f := by simp at fw; exact Ne.symm fw
  have em : e ∈ p :: E ∧ e ≠ b ∧ e ≠ h := by
    have ed := perm.subset (List.mem_append_left _ List.mem_cons_self)
    rcases List.mem_cons.mp ed with eq | ep
    · rw [eq]
      exact ⟨List.mem_cons_of_mem _ n.ha, n.ab, n.ah⟩
    rcases List.mem_cons.mp ep with eq | eg
    · rw [eq]
      exact ⟨List.mem_cons_self, (s.ep n.hb).symm, (s.ep n.hh).symm⟩
    obtain ⟨he, _, eb, eh⟩ := (mem_rest s.nd).mp eg
    exact ⟨List.mem_cons_of_mem _ he, eb, eh⟩
  obtain ⟨fm, fb, fh, _⟩ := plan.member s n (k := f)
    (last.loc.subset (List.mem_append_right _ (by simp)))
  obtain ⟨_, wb, wh, room⟩ := plan.member s n (k := w)
    (last.loc.subset (List.mem_append_right _ (by simp)))
  have xf := last.high.trans plan.high
  have xw := last.low
  have low := plan.low
  have small : ∀ k, k ≠ e → k ≠ f → x k ≤ t := by
    intro k ke kf
    by_cases kl : k ∈ L
    · exact Nat.le_trans (ext.fit k kl) (Nat.min_le_right ..)
    have pairSum := ext.pair
    by_cases kb : k = b
    · rw [kb]
      omega
    by_cases kh : k = h
    · rw [kh]
      omega
    have mem : k ∈ a :: p :: rest E a b h := by
      rcases s.full k with he | eq | hl
      · by_cases ka : k = a
        · exact List.mem_cons.mpr (.inl ka)
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          ((mem_rest s.nd).mpr ⟨he, ka, kb, kh⟩))
      · simp [eq]
      · exact False.elim (kl hl)
    have saved := perm.mem_iff.mpr mem
    rcases List.mem_append.mp saved with front | back
    · have kz := (List.mem_cons.mp front).resolve_left ke
      exact plan.ordinary (x k) (by rw [← vals]; exact List.mem_map_of_mem kz)
    · have kw := List.mem_singleton.mp ((List.mem_cons.mp back).resolve_left kf)
      rw [kw, xw]
      have := fee_le φ
      omega
  have bound : ∀ k, x k ≤ c k := by
    intro k
    by_cases kl : k ∈ L
    · exact Nat.le_trans (ext.fit k kl) (Nat.min_le_left ..)
    have cap : t + 1 ≤ c k := by
      rcases s.full k with he | eq | hl
      · exact Nat.le_trans n.room (s.high k he)
      · rw [eq]
        exact n.room
      · exact False.elim (kl hl)
    by_cases ke : k = e
    · rw [ke, xe]
      by_cases big : t + 1 < A
      · rw [fixed big]
        exact n.fit
      rw [ke] at cap
      omega
    by_cases kf : k = f
    · rw [kf, xf]
      exact kf ▸ cap
    have := small k ke kf
    omega
  have total : Transfers.total x = R := by
    have eq := (perm.map x).sum_nat
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, vals, xe, xf, xw] at eq
    rw [n.total_eq s x, ext.pair]
    have := ext.sum
    have := plan.total
    have := n.j_eq s
    omega
  exact ⟨e, ⟨bound, total⟩, ⟨em.1, fm, em.2.1, em.2.2, fb, fh, ef, fixed, xe, xf, small⟩,
    ext.pair, ext.side, ext.zero, we, wf, wb, wh, room, plan.tail,
    fun fee => ⟨by omega, ext.rich fee⟩, fun fee => ⟨by omega, ext.spare fee⟩⟩

end Plan

#print axioms Plan.ready

end Transfers.Batch.Delta
