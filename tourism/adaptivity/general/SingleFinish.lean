import SingleShape

/-!
# Two feasible endpoints after any order of replies

All answers outside the two remaining places have already been issued.
The new recipient g need not be the old recipient i. Both first-row
witnesses use the reallocated companions and the same g.
-/

namespace Transfers.One

variable {m : Nat} {c z w x y r : Row m} {R h k d s b : Nat} {u v : Int}
variable {E A Y Z G U W K C B L : List (Fin m)} {M : List Nat} {i j g f : Fin m}

private theorem preserve (st : Stage c z R h k d u v E i j A s) (tr : Transfer j i z w)
    (prior : Prior c z w k v E A i j Y Z) (parts : Parts E A Y G U W)
    (pool : Pool c z i j A Y K C B) (hg : g ∈ B) (forced : i ∈ Y → f = j)
    (xg : x g = z i) (yg : y g = z i + 1)
    (xlow : ∀ t, t ∉ B → x t ≤ z t) (ylow : ∀ t, t ∉ B → y t ≤ z t)
    (yj : f = j → y j ≤ w j) :
    Supports (other c x) k v W ∧ Supports (other c y) k v W := by
  have sub : W ⊆ Y := fun {a} ha => ((parts.w a).mp ha).2.2
  have miss : i ∉ W := fun hi => st.frame.mi ((parts.w i).mp hi).1
  have room := pool.room g hg
  constructor
  · apply relocate (i := i) (g := g) prior.nd prior.len prior.pass sub miss
    · exact fun t ht ti eq => pool.avoid t ht ti (eq.symm ▸ hg)
    · unfold other
      omega
    · intro t ht ti
      have := xlow t (pool.avoid t ht ti)
      unfold other
      omega
  · by_cases fj : f = j
    · have keep : W ⊆ Z := fun {t} ht =>
        prior.keep t (sub ht) (fun eq => miss (eq ▸ ht))
      have safe (t : Fin m) (ht : t ∈ Z) (ti : t ≠ i) : t ∉ B := by
        by_cases tj : t = j
        · subst t
          exact pool.miss
        exact pool.avoid t (prior.subset t ht tj) ti
      apply relocate (i := i) (g := g) prior.nd' prior.len' prior.pass' keep miss
      · exact fun t ht ti eq => safe t ht ti (eq.symm ▸ hg)
      · have := tr.gain
        unfold other
        omega
      · intro t ht ti
        have ly : y t ≤ w t := by
          by_cases tj : t = j
          · subst t
            exact yj fj
          · rw [← tr.off t tj ti]
            exact ylow t (safe t ht ti)
        unfold other
        omega
    · have keep (t : Fin m) (ht : t ∈ Y) : other c z t ≤ other c y t := by
        have ti : t ≠ i := fun eq => fj (forced (eq ▸ ht))
        have := ylow t (pool.avoid t ht ti)
        unfold other
        omega
      refine ⟨Y, prior.nd, prior.len, sub, ?_⟩
      have := mass_sum_le keep
      have := prior.pass
      omega

theorem complete (st : Stage c z R h k d u v E i j A s) (tr : Transfer j i z w)
    (prior : Prior c z w k v E A i j Y Z) (parts : Parts E A Y G U W)
    (pool : Pool c z i j A Y K C B) (perm : (g :: f :: L).Perm (j :: B))
    (vals : (L.map r).Perm (K.map z ++ M)) (sm : ∀ n ∈ M, n ≤ s)
    (off : ∀ a, a ∉ j :: B → r a = z a) (rj : f ≠ j → r j ≤ z j)
    (hg : g ∈ B) (forced : i ∈ Y → f = j) (fj : f = j → b ≤ z j)
    (pos : 0 < b) (hb : b ≤ s)
    (sum : ((j :: B).map z).sum = z i + b + (L.map r).sum) :
    ∃ x y X, Endpoints c z R h k s u v W X x y ∧ g ∈ X ∧
      y g = z i + 1 ∧ y f = b - 1 ∧ (∀ a ∈ C, a ∈ X ∧ y a = z a) ∧
      (∀ a, a ≠ g → a ≠ f → x a = r a ∧ y a = r a) := by
  have nd := List.nodup_cons.mpr ⟨pool.miss, pool.nd⟩
  have ns := perm.nodup_iff.mpr nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at ns
  have fs : f ∈ j :: B := perm.mem_iff.mp (List.mem_cons_of_mem _ List.mem_cons_self)
  have room := st.jump.room
  have low := st.jump.low
  have fit (a : Fin m) (ha : a ∈ L) : r a ≤ c a := by
    have inside : a ∈ j :: B :=
      perm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha))
    rcases List.mem_cons.mp inside with aj | ab
    · subst a
      exact Nat.le_trans (rj (fun eq => ns.2.1 (eq.symm ▸ ha))) (st.hz.1 j)
    · have := pool.room a ab
      rcases List.mem_append.mp (vals.mem_iff.mp (List.mem_map_of_mem (f := r) ha)) with hK | hM
      · obtain ⟨t, tk, eq⟩ := List.mem_map.mp hK
        have := pool.bound t tk
        omega
      · have := sm _ hM
        omega
  have fitF : b ≤ c f := by
    rcases List.mem_cons.mp fs with eq | h
    · rw [eq]
      exact Nat.le_trans (fj eq) (st.hz.1 j)
    · have := pool.room f h
      omega
  have cap := pool.room g hg
  obtain ⟨x, hx, xg, xf, xo⟩ := fill_pair st.hz nd perm off fit (by omega) fitF sum
  obtain ⟨y, hy, yg, yf, yo⟩ := fill_pair (s := z i + 1) (t := b - 1)
    st.hz nd perm off fit (by omega) (by omega) (by omega)
  obtain ⟨D, ndD, sub, inside, make⟩ := pool_shape st pool perm vals sm off
  obtain ⟨px, sx⟩ := make x (by omega) xo
  obtain ⟨py, sy⟩ := make y (by omega) yo
  have cx : Cut x h s u (g :: D) := by
    simpa using cut_from_perm (b := 0) st.jump ndD px xg sx
  have cy : Cut y h s (u + 1) (g :: D) := by
    simpa using cut_from_perm (b := 1) st.jump ndD py yg sy
  have att : s ∈ (g :: D).map x := by
    rw [List.map_cons, xg]
    exact (px.cons _).mem_iff.mpr st.jump.att
  have unchanged (a : Fin m) (away : a ∉ j :: B) : x a = z a ∧ y a = z a := by
    have ha := away
    rw [← perm.mem_iff, List.mem_cons, List.mem_cons, not_or, not_or] at ha
    exact ⟨(xo a ha.1 ha.2.1).trans (off a away), (yo a ha.1 ha.2.1).trans (off a away)⟩
  have wa (a : Fin m) (ha : a ∈ W) : a ∉ j :: B := by
    obtain ⟨he, _, hy'⟩ := (parts.w a).mp ha
    have aj : a ≠ j := fun eq => st.frame.mj (eq ▸ he)
    have ai : a ≠ i := fun eq => st.frame.mi (eq ▸ he)
    exact fun e => (List.mem_cons.mp e).elim aj (pool.avoid a hy' ai)
  have sep (a : Fin m) (ha : a ∈ W) : a ∉ g :: D := by
    intro e
    rcases List.mem_cons.mp e with eq | hd
    · subst a
      exact wa g ha (List.mem_cons_of_mem _ hg)
    · exact (inside a hd).elim (wa a ha) ((parts.w a).mp ha).2.1
  have hj : f = j → y j ≤ w j := by
    intro e
    have := fj e
    have := tr.loss
    rw [e] at yf
    omega
  have keep (a : Fin m) (ha : a ∉ B) : x a ≤ z a ∧ y a ≤ z a := by
    by_cases aj : a = j
    · subst a
      have gj : j ≠ g := fun eq => ha (eq.symm ▸ hg)
      by_cases fj' : f = j
      · have := fj fj'
        rw [fj'] at xf yf
        omega
      rw [xo j gj (Ne.symm fj'), yo j gj (Ne.symm fj')]
      exact ⟨rj fj', rj fj'⟩
    · obtain ⟨ex, ey⟩ := unchanged a (by simp [aj, ha])
      exact ⟨Nat.le_of_eq ex, Nat.le_of_eq ey⟩
  obtain ⟨left, right⟩ := preserve st tr prior parts pool hg forced xg yg
    (fun a ha => (keep a ha).1) (fun a ha => (keep a ha).2) hj
  exact ⟨x, y, g :: D, ⟨hx, hy, cx, att, cy, sep,
    fun a ha => unchanged a (wa a ha), left, right⟩, List.mem_cons_self, yg, yf,
    fun a ha => ⟨List.mem_cons_of_mem _ (sub ha),
      (unchanged a (pool.clear st.jump a ha)).2⟩, fun a ag af => ⟨xo a ag af, yo a ag af⟩⟩

/-- If G is empty, the last unasked position g can be selected after all
    companion values have been distributed. -/
theorem assigned (st : Stage c z R h k d u v E i j A s)
    (tr : Transfer j i z w) (prior : Prior c z w k v E A i j Y Z)
    (parts : Parts E A Y [] U W) (ch : Choice z i A U K C)
    (perm : (g :: L).Perm (i :: K)) (vals : L.map r = K.map z)
    (off : ∀ t, t ∉ j :: i :: K → r t = z t) :
    ∃ x y X, Endpoints c z R h k s u v W X x y ∧ g ∈ X ∧
      y g = z i + 1 ∧ y j = z j - 1 ∧ (∀ a ∈ C, a ∈ X ∧ y a = z a) ∧
      (∀ a, a ≠ g → a ≠ j → x a = r a ∧ y a = r a) := by
  have pool := prepare st prior parts ch
  rw [List.append_nil] at pool
  have places := (List.Perm.swap j g L).trans (perm.cons j)
  apply complete (M := []) st tr prior parts pool places (by rw [vals, List.append_nil])
    (by simp) off (by simp) (perm.mem_iff.mp List.mem_cons_self) (fun _ => rfl)
    (fun _ => Nat.le_refl _) st.jump.pos (st.jump.small j st.frame.ij.symm st.jump.mj)
  simp only [List.map_cons, List.sum_cons, vals]
  omega

#print axioms complete

end Transfers.One
