import BatchBounds

/-!
# Reserving a last answer in the set outside the witness pair

There are d possible locations for the last entry. If the whole budget
is spent on these locations, all external columns remain hidden. If one
location remains, at least one of the two witness columns remains, too.
-/

namespace Transfers.Batch

variable {m : Nat} {c x y z w : Row m} {R d A t : Nat} {u v : Int}
variable {E L : List (Fin m)} {p i j a b h : Fin m}

variable {M : List (Fin m)} {N T : Nat} {values : List Nat}

def pool (E : List (Fin m)) (p b h : Fin m) : List (Fin m) :=
  p :: (E.erase b).erase h

theorem mem_pool (nd : E.Nodup) :
    i ∈ pool E p b h ↔ i = p ∨ i ∈ E ∧ i ≠ b ∧ i ≠ h := by
  simp only [pool, List.mem_cons, (nd.erase b).mem_erase_iff, nd.mem_erase_iff]
  exact or_congr Iff.rfl ⟨fun ⟨ih, ib, he⟩ => ⟨he, ib, ih⟩,
    fun ⟨he, ib, ih⟩ => ⟨ih, ib, he⟩⟩

namespace Normal

variable (n : Normal c R u v E p L a b h A t) (s : Setup c R d u v E p L)
include n s

theorem pool_len : (pool E p b h).length = d := by
  have hh := s.nd.mem_erase_iff.mpr ⟨n.bh.symm, n.hh⟩
  rw [pool, List.length_cons, List.length_erase_of_mem hh, List.length_erase_of_mem n.hb, s.len]
  have := s.three
  omega

omit n in
theorem pool_nd (b h : Fin m) : (pool E p b h).Nodup := by
  have fresh : p ∉ (E.erase b).erase h :=
    fun hp => s.mp (List.mem_of_mem_erase (List.mem_of_mem_erase hp))
  exact List.nodup_cons.mpr ⟨fresh, (s.nd.erase b).erase h⟩

theorem pool_cap (i) (hi : i ∈ pool E p b h) : c p ≤ c i := by
  rcases (mem_pool s.nd).mp hi with rfl | he
  · exact Nat.le_refl _
  · exact s.high i he.1

theorem pool_off : b ∉ pool E p b h ∧ h ∉ pool E p b h := by
  simp [mem_pool s.nd, s.ep n.hb, s.ep n.hh]

omit n in
theorem pool_tail (b h : Fin m) (hi : i ∈ L) : i ∉ pool E p b h := by
  simp [mem_pool s.nd, s.lp hi, s.outside hi]

theorem pool_total (x : Row m) :
    total x = ((pool E p b h).map x).sum + x b + x h + (L.map x).sum := by
  have hh := s.nd.mem_erase_iff.mpr ⟨n.bh.symm, n.hh⟩
  rw [s.total_eq, list_mass x n.hb, list_mass x hh, pool, List.map_cons, List.sum_cons]
  omega

end Normal

/-- A passing row can be made to fail by a transfer on i,j. -/
def FlipAt (c : Row m) (R : Nat) (u v : Int) (x : Row m) (i j : Fin m) : Prop :=
  ∃ y, Feasible c R y ∧ Transfer i j x y ∧ ¬ Pass c u v y

private theorem last_position {P C : List (Fin m)}
    (perm : (P ++ C).Perm M) (vals : (P ++ C).map x = values ++ [T])
    (small : ∀ n ∈ values, n < T) :
    ∃ i ∈ M, x i = T ∧ ((M.erase i).map x).Perm values ∧
      (0 < C.length → i ∉ P) := by
  have all : (M.map x).Perm (T :: values) := by
    have h := (perm.map x).symm
    rw [vals] at h
    exact h.trans List.perm_append_comm
  obtain ⟨i, hi, xi⟩ := List.mem_map.mp (all.mem_iff.mpr List.mem_cons_self)
  have rem := ((List.perm_cons_erase hi).map x).symm.trans all
  rw [List.map_cons, xi] at rem
  refine ⟨i, hi, xi, rem.cons_inv, ?_⟩
  intro pos hp
  have le : P.length ≤ values.length := by
    have := congrArg List.length vals
    simp only [List.length_map, List.length_append, List.length_singleton] at this
    omega
  have e : P.map x = values.take P.length := by
    have h := congrArg (List.take P.length) vals
    rw [← List.map_take, List.take_left, List.take_append_of_le_length le] at h
    exact h
  have mem : x i ∈ values.take P.length := e ▸ List.mem_map_of_mem hp
  have := small (x i) (List.mem_of_mem_take mem)
  omega

/-- A single last entry and two protected columns suffice to force d+1
    queries whenever the indicated transfers exist. -/
theorem last_obstruction (ok : AdaptiveAtMost c R (vote c u v) d)
    (nd : M.Nodup) (len : M.length = d) (mb : b ∉ M) (mh : h ∉ M) (bh : b ≠ h)
    (z : Row m) (size : values.length + 1 = d) (small : ∀ n ∈ values, n < T)
    (finish : ∀ x : Row m, ∀ i ∈ M, x i = T → ((M.erase i).map x).Perm values →
      (∀ k, k ∉ M → x k = z k) →
      Feasible c R x ∧ Pass c u v x ∧
      (∀ j ∈ M, j ≠ i → FlipAt c R u v x i j) ∧
      (∀ j, j = b ∨ j = h → FlipAt c R u v x i j) ∧
      (∃ y, Feasible c R y ∧ ¬ Pass c u v y ∧ Agree M x y)) : False := by
  have tooShort : d + 1 ≤ d := by
    apply schedule_values (z := z) (L := values ++ [T]) ok nd
      (by rw [List.length_append, List.length_singleton, size, len])
    intro P C Q perm out short x vals off
    obtain ⟨i, hi, xi, rem, hidden⟩ := last_position perm vals small
    obtain ⟨hx, pass, inside, pair, ext⟩ := finish x i hi xi rem off
    have plen := perm.length_eq.trans len
    rw [List.length_append] at plen
    have miss (k) (hk : k ∈ M) : k ∉ Q := fun hq => out k hq hk
    have alt : ∃ y, Feasible c R y ∧ ¬ Pass c u v y ∧ Agree (P ++ Q) x y := by
      by_cases pos : 0 < C.length
      · have mi : i ∉ P ++ Q := by simp [hidden pos, miss i hi]
        have take (j) (mj : j ∉ P ++ Q) (flip : FlipAt c R u v x i j) :
            ∃ y, Feasible c R y ∧ ¬ Pass c u v y ∧ Agree (P ++ Q) x y := by
          obtain ⟨y, hy, tr, fail⟩ := flip
          exact ⟨y, hy, fail, transfer_agree tr mi mj⟩
        by_cases two : 2 ≤ C.length
        · have parts := List.nodup_append.mp (perm.nodup_iff.mpr nd)
          obtain ⟨j, hj, ne⟩ := untouched (Q := [i]) parts.2.1
            (by rw [List.length_singleton]; omega)
          have hj' := perm.mem_iff.mp (List.mem_append_right P hj)
          have mj : j ∉ P := fun hp => parts.2.2 j hp j hj rfl
          exact take j (by simp [mj, miss j hj']) (inside j hj' (by simpa using ne))
        · obtain ⟨j, hj, mj⟩ := untouched (Q := Q)
            (show [b, h].Nodup by simp [bh])
            (by simp only [List.length_cons, List.length_nil]; omega)
          have pairMem : j = b ∨ j = h := by simpa using hj
          have away : j ∉ M := by rcases pairMem with rfl | rfl <;> assumption
          have jp : j ∉ P := fun hp => away (perm.subset (List.mem_append_left _ hp))
          exact take j (by simp [jp, mj]) (pair j pairMem)
      · obtain ⟨y, hy, fail, agree⟩ := ext
        have nil := List.length_eq_zero_iff.mp (show Q.length = 0 by omega)
        rw [nil, List.append_nil]
        exact ⟨y, hy, fail, fun k hk => agree k (perm.subset (List.mem_append_left _ hk))⟩
    obtain ⟨y, hy, fail, agree⟩ := alt
    exact ⟨x, y, hx, hy, fun eq => fail (vote_true.mp (eq ▸ vote_true.mpr pass)),
      fun _ _ => rfl, agree⟩
  omega

#print axioms last_obstruction

end Transfers.Batch
