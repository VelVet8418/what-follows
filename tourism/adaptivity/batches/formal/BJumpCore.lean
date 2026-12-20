import BJumpDefs

/-!
# Filling the last two places of a query schedule

V consists of all variable positions. A companion may move within M,
so M excludes the marked donor when there is one. D records the places
that have already received the ordinary list of values.
-/

namespace Transfers.Batch.JumpRule

variable {m : Nat} {c z r : Row m} {R b : Nat} {u : Int}
  {E M V U D : List (Fin m)} {i j a g f : Fin m} {P Q : List Nat}

def Profile (z : Row m) (i a : Fin m) (M : List (Fin m)) (P : List Nat) : Prop :=
  (a ∉ M ∧ ∀ n ∈ P, n ≤ min (z i) (z a)) ∨
  (a ∈ M ∧ z a ≤ z i + 1 ∧
    ∃ T, P.Perm (z a :: T) ∧ ∀ n ∈ T, n ≤ min (z i) (z a))

theorem Profile.reorder (prof : Profile z i a M P) (perm : Q.Perm P) :
    Profile z i a M Q := by
  rcases prof with ⟨ma, low⟩ | ⟨ha, fit, T, pt, low⟩
  · exact .inl ⟨ma, fun n hn => low n (perm.mem_iff.mp hn)⟩
  · exact .inr ⟨ha, fit, T, perm.trans pt, low⟩

theorem Profile.append_last (prof : Profile z i a M P) (small : b ≤ min (z i) (z a)) :
    Profile z i a M (P ++ [b]) := by
  have add (T : List Nat) (low : ∀ n ∈ T, n ≤ min (z i) (z a)) :
      ∀ n ∈ T ++ [b], n ≤ min (z i) (z a) := by
    intro n hn
    rcases List.mem_append.mp hn with ht | hb
    · exact low n ht
    · rw [List.mem_singleton.mp hb]
      exact small
  rcases prof with ⟨ma, low⟩ | ⟨ha, fit, T, pt, low⟩
  · exact .inl ⟨ma, add P low⟩
  · exact .inr ⟨ha, fit, T ++ [b], pt.append_right _, add T low⟩

/-- Pick a particular occurrence of the companion value, even under ties.
Erasing that occurrence leaves only entries bounded by both peak values. -/
private theorem separate (prof : Profile z i a M (D.map r)) :
    (∀ k ∈ D, r k ≤ z i + 1) ∧
    ((a ∉ M ∧ ∀ k ∈ D, r k ≤ min (z i) (z a)) ∨
      (a ∈ M ∧ ∃ t ∈ D, r t = z a ∧ ∀ k ∈ D, k ≠ t → r k ≤ min (z i) (z a))) := by
  rcases prof with ⟨ma, low⟩ | ⟨ha, fit, T, vals, low⟩
  · have le (k) (hk : k ∈ D) := low _ (List.mem_map_of_mem (f := r) hk)
    exact ⟨fun k hk => Nat.le_succ_of_le (Nat.le_trans (le k hk) (Nat.min_le_left ..)),
      .inl ⟨ma, le⟩⟩
  obtain ⟨t, ht, val⟩ := List.mem_map.mp (vals.mem_iff.mpr List.mem_cons_self)
  have tail := ((List.perm_cons_erase ht).map r).symm.trans vals
  rw [List.map_cons, val] at tail
  have rest (k) (hk : k ∈ D) (kt : k ≠ t) : r k ≤ min (z i) (z a) :=
    low _ (tail.cons_inv.mem_iff.mp (List.mem_map_of_mem ((List.mem_erase_of_ne kt).mpr hk)))
  refine ⟨?_, .inr ⟨ha, t, ht, val, rest⟩⟩
  intro k hk
  by_cases kt : k = t
  · rw [kt, val]
    exact fit
  · exact Nat.le_succ_of_le (Nat.le_trans (rest k hk kt) (Nat.min_le_left ..))

structure Filled (c z r : Row m) (R b : Nat) (i a : Fin m) (M V : List (Fin m))
    (x y : Row m) (g f t : Fin m) : Prop where
  hx : Feasible c R x
  hy : Feasible c R y
  mg : g ∈ M
  gt : g ≠ t
  fixed : a ∉ M → t = a
  moved : a ∈ M → t ∈ M
  xg : x g = z i
  yg : y g = z i + 1
  xf : x f = b
  yf : y f = b - 1
  xt : x t = z a
  yt : y t = z a
  small : ∀ k, k ≠ g → k ≠ t →
    x k ≤ min (z i) (z a) ∧ y k ≤ min (z i) (z a)
  off : ∀ k, k ∉ V → x k = z k ∧ y k = z k
  step : Transfer f g x y
  answers : ∀ k, k ≠ g → k ≠ f → x k = r k ∧ y k = r k

theorem complete (jump : Jump c R u E z i j a)
    (nd : V.Nodup) (perm : (g :: f :: U).Perm V)
    (off : ∀ k, k ∉ V → r k = z k)
    (inc : i ∈ V) (sub : M ⊆ V) (fixed : a ∉ M → a ∉ V)
    (mg : g ∈ M) (room : ∀ k ∈ M, z i + 1 ≤ c k)
    (asked : D ⊆ U) (ordinary : D ⊆ M)
    (extra : ∀ k ∈ U, k ∉ D → r k ≤ min (z i) (z a) ∧ r k ≤ c k)
    (prof : Profile z i a M (D.map r))
    (pos : 0 < b) (small : b ≤ min (z i) (z a)) (fit : b ≤ c f)
    (sum : (V.map z).sum = z i + b + (U.map r).sum) :
    ∃ x y t, Filled c z r R b i a M V x y g f t := by
  obtain ⟨bound, marks⟩ := separate prof
  have loc := perm.nodup_iff.mpr nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at loc
  have gv := sub mg
  have fv : f ∈ V := perm.mem_iff.mp (List.mem_cons_of_mem _ List.mem_cons_self)
  have choose : ∃ t, t ≠ g ∧ t ≠ f ∧ r t = z a ∧ (a ∉ M → t = a) ∧
      (a ∈ M → t ∈ M) ∧ (∀ k ∈ D, k ≠ t → r k ≤ min (z i) (z a)) := by
    rcases marks with ⟨ma, low⟩ | ⟨ha, t, ht, val, low⟩
    · have av := fixed ma
      exact ⟨a, fun e => av (e.symm ▸ gv), fun e => av (e.symm ▸ fv), off a av,
        fun _ => rfl, id, fun k hk _ => low k hk⟩
    · have tu := asked ht
      exact ⟨t, fun e => loc.1.2 (e ▸ tu), fun e => loc.2.1 (e ▸ tu), val,
        fun miss => False.elim (miss ha), fun _ => ordinary ht, low⟩
  obtain ⟨t, tg, tf, val, keep, move, low⟩ := choose
  have feasible (k) (hk : k ∈ U) : r k ≤ c k := by
    by_cases hd : k ∈ D
    · exact Nat.le_trans (bound k hd) (room k (ordinary hd))
    · exact (extra k hk hd).2
  have space := room g mg
  obtain ⟨x, hx, xg, xf, xo⟩ := fill_pair jump.hz nd perm off feasible
    (Nat.le_of_succ_le space) fit sum
  obtain ⟨y, hy, yg, yf, yo⟩ := fill_pair jump.hz nd perm off feasible
    space (t := b - 1) (Nat.le_trans (Nat.sub_le ..) fit) (by omega)
  have tr : Transfer f g x y :=
    ⟨Ne.symm loc.1.1, by omega, by omega, fun k kf kg => (xo k kg kf).trans (yo k kg kf).symm⟩
  refine ⟨x, y, t, hx, hy, mg, tg.symm, keep, move, xg, yg, xf, yf,
    (xo t tg tf).trans val, (yo t tg tf).trans val, ?_, ?_, tr,
    fun k kg kf => ⟨xo k kg kf, yo k kg kf⟩⟩
  · intro k kg kt
    by_cases kf : k = f
    · subst k
      omega
    rw [xo k kg kf, yo k kg kf, and_self]
    by_cases ku : k ∈ U
    · by_cases kd : k ∈ D
      · exact low k kd kt
      · exact (extra k ku kd).1
    have kv : k ∉ V := by
      rw [← perm.mem_iff]
      simp [kg, kf, ku]
    have ka : k ≠ a := by
      intro eq
      subst k
      exact kt (keep (fun ha => kv (sub ha))).symm
    rw [off k kv]
    exact jump.small k (fun e => kv (e.symm ▸ inc)) ka
  · intro k hk
    have kg : k ≠ g := fun e => hk (e.symm ▸ gv)
    have kf : k ≠ f := fun e => hk (e.symm ▸ fv)
    exact ⟨(xo k kg kf).trans (off k hk), (yo k kg kf).trans (off k hk)⟩

#print axioms complete

end Transfers.Batch.JumpRule
