import DimCore

/-!
# Directing a boundary transfer and pairing the second-row witnesses

The crossing and witness arguments follow WitnessN. Here the two
minima must also survive reorientation and the frame length is d-1.
-/

namespace Transfers.Dimension

variable {m : Nat} {c x z w : Row m} {R h k d s r : Nat} {u v : Int}
variable {i j : Fin m} {E A H Y : List (Fin m)}

/-- The net change on a duplicate-free list is one unit for the
recipient minus one unit for the donor, when present. -/
theorem transfer_sum {L : List (Fin m)} (tr : Transfer i j z w) (nd : L.Nodup) :
    (L.map z).sum + (if j ∈ L then 1 else 0) =
    (L.map w).sum + (if i ∈ L then 1 else 0) := by
  induction L with
  | nil => simp
  | cons t L ih =>
    obtain ⟨ht, hd⟩ := List.nodup_cons.mp nd
    have eq := ih hd
    by_cases ti : t = i
    · subst t
      have := tr.loss
      simp [ht, tr.distinct.symm] at eq ⊢
      omega
    by_cases tj : t = j
    · subst t
      have := tr.gain
      simp [ht, tr.distinct] at eq ⊢
      omega
    have := tr.off t ti tj
    simp [Ne.symm ti, Ne.symm tj]
    omega

theorem cut_sum {L : List (Fin m)} (hi : i ∈ L) (x : Row m) :
    (L.map x).sum = x i + ((L.erase i).map x).sum := by
  simpa only [List.map_cons, List.sum_cons] using ((List.perm_cons_erase hi).map x).sum_nat

private theorem capped {L : List (Fin m)} (fail : ¬ AboveN z h u)
    (nd : L.Nodup) (len : L.length = h) : (↑(L.map z).sum : Int) ≤ u :=
  Int.le_of_not_gt fun lt => fail ⟨L, nd, len, lt⟩

/-- A crossing witness contains the recipient and omits the donor. -/
private theorem crossing (tr : Transfer j i z w)
    (fail : ¬ AboveN z h u) (pass : AboveN w h u) :
    ∃ A : List (Fin m), A.Nodup ∧ A.length + 1 = h ∧ i ∉ A ∧ j ∉ A ∧
      (↑(z i + (A.map z).sum) : Int) = u := by
  obtain ⟨W, nd, len, big⟩ := pass
  have bound := capped fail nd len
  have delta := transfer_sum tr nd
  have hi : i ∈ W := by
    apply Decidable.byContradiction
    intro miss
    rw [ite_eq_right miss] at delta
    omega
  have mj : j ∉ W := by
    intro hj
    rw [ite_eq_left hi, ite_eq_left hj] at delta
    omega
  rw [ite_eq_left hi, ite_eq_right mj] at delta
  refine ⟨W.erase i, nd.erase i, (List.perm_cons_erase hi).length_eq.symm.trans len,
    nd.not_mem_erase, fun e => mj (List.mem_of_mem_erase e), ?_⟩
  rw [← cut_sum hi z]
  omega

/-- An h-set attaining the integer cap contains all cells strictly larger
than its minimum. Otherwise replacing a minimum cell would exceed the cap. -/
private theorem cap_threshold {L : List (Fin m)} (fail : ¬ AboveN z h u)
    (nd : L.Nodup) (len : L.length = h) (ne : L ≠ [])
    (cap : (↑(L.map z).sum : Int) = u) :
    ∃ s, s ∈ L.map z ∧ (∀ k ∈ L, s ≤ z k) ∧ (∀ k, k ∉ L → z k ≤ s) := by
  have ne' : L.map z ≠ [] := fun e => ne (List.map_eq_nil_iff.mp e)
  obtain ⟨hs, low⟩ := List.min?_eq_some_iff.mp (List.min?_eq_some_min ne')
  refine ⟨(L.map z).min ne', hs, fun k hk => low _ (List.mem_map_of_mem hk), ?_⟩
  obtain ⟨r, hr, eq⟩ := List.mem_map.mp hs
  intro t ht
  have fresh : t ∉ L.erase r := fun e => ht (List.mem_of_mem_erase e)
  have altND : (t :: L.erase r).Nodup := List.nodup_cons.mpr ⟨fresh, nd.erase r⟩
  have altLen : (t :: L.erase r).length = h := (List.perm_cons_erase hr).length_eq.symm.trans len
  have bound := capped fail altND altLen
  rw [List.map_cons, List.sum_cons] at bound
  rw [cut_sum hr z] at cap
  omega

private theorem extract_cross (hw : Feasible c R w) (tr : Transfer j i z w)
    (fail : ¬ AboveN z h u) (pass : AboveN w h u) : ∃ A s, Cross c z h u i j A s := by
  obtain ⟨A, nd, len, mi, mj, cap⟩ := crossing tr fail pass
  have nd' : (i :: A).Nodup := List.nodup_cons.mpr ⟨mi, nd⟩
  have cap' : (↑((i :: A).map z).sum : Int) = u := by simpa using cap
  obtain ⟨s, att, low, small⟩ := cap_threshold fail nd' len (by simp) cap'
  have pos : 0 < z j := by
    rw [tr.loss]
    exact Nat.zero_lt_succ _
  have room : z i + 1 ≤ c i := tr.gain ▸ hw.1 i
  exact ⟨A, s, nd, len, mi, mj, pos, room, cap, att, low i List.mem_cons_self,
    fun t ht => low t (List.mem_cons_of_mem _ ht),
    fun t ti ta => small t (by simp [ti, ta])⟩

/-- Direct the transfer from the failing table to the passing table. -/
private theorem order_edge (frame : Frame c h k d E i j)
    (edge : Edge c R (voteN c h k u v) i j) :
    ∃ (z w : Row m) (a b : Fin m), Frame c h k d E a b ∧
      Feasible c R z ∧ Feasible c R w ∧ Transfer b a z w ∧
      ¬ PassN c h k u v z ∧ PassN c h k u v w := by
  obtain ⟨z, w, hz, hw, tr, flip⟩ := edge
  by_cases bz : voteN c h k u v z = true
  · have rev : Transfer j i w z :=
      ⟨tr.distinct.symm, tr.gain, tr.loss, fun t tj ti => (tr.off t ti tj).symm⟩
    exact ⟨w, z, i, j, frame, hw, hz, rev,
      fun p => flip (bz.trans (voteN_true.mpr p).symm), voteN_true.mp bz⟩
  · have bw : voteN c h k u v w ≠ false :=
      fun eq => flip ((Bool.eq_false_iff.mpr bz).trans eq.symm)
    rw [Ne, Bool.not_eq_false] at bw
    exact ⟨z, w, j, i, reverse_frame frame, hz, hw, tr,
      fun p => bz (voteN_true.mpr p), voteN_true.mp bw⟩

/-- The oriented problem has the same fixed and adaptive budgets. -/
theorem orient (frame : Frame c h k (d-1) E i j)
    (lim : Limit c R h k d u v) (edge : Edge c R (voteN c h k u v) i j) :
    ∃ (R' h' k' : Nat) (u' v' : Int) (z : Row m) (i' j' : Fin m)
      (A : List (Fin m)) (s : Nat), Limit c R' h' k' d u' v' ∧
      Arena c z R' h' k' d u' v' E i' j' A s ∧
      ((∃ w, Feasible c R' w ∧ Transfer j' i' z w ∧
        AboveN (other c z) k' v' ∧ AboveN (other c w) k' v') ∨
        ∃ H r, Cross c (other c z) k' v' j' i' H r) := by
  have directed : ∃ (R' h' k' : Nat) (u' v' : Int) (z w : Row m) (a b : Fin m),
      Limit c R' h' k' d u' v' ∧ Frame c h' k' (d-1) E a b ∧
      Feasible c R' z ∧ Feasible c R' w ∧ Transfer b a z w ∧
      ¬ AboveN z h' u' ∧ PassN c h' k' u' v' w := by
    obtain ⟨z, w, a, b, f, hz, hw, tr, fail, pass⟩ := order_edge frame edge
    by_cases first : AboveN z h u
    · have pass' : PassN c k h v u (other c w) := by
        rw [PassN, other_other hw]
        exact ⟨pass.2, pass.1⟩
      exact ⟨total c - R, k, h, v, u, other c z, other c w, b, a,
        lim.flip hz, exchange_frame f, other_feasible hz, other_feasible hw,
        Batch.comp_transfer tr hz hw, fun p => fail ⟨first, p⟩, pass'⟩
    · exact ⟨R, h, k, u, v, z, w, a, b, lim, f, hz, hw, tr, first, pass⟩
  obtain ⟨R', h', k', u', v', z, w, a, b, lim', f, hz, hw, tr, fail, pass⟩ := directed
  obtain ⟨A, s, jump⟩ := extract_cross hw tr fail pass.1
  refine ⟨R', h', k', u', v', z, a, b, A, s, lim', ⟨lim'.tree.1, hz, f, jump⟩, ?_⟩
  by_cases before : AboveN (other c z) k' v'
  · exact .inl ⟨w, hw, tr, before, pass.2⟩
  · exact .inr (extract_cross (other_feasible hw) (Batch.comp_transfer tr hz hw) before pass.2)

private def CanOmit (x : Row m) (k : Nat) (v : Int) (i : Fin m) : Prop :=
  ∃ Y : List (Fin m), Y.Nodup ∧ Y.length = k ∧ v < (↑(Y.map x).sum : Int) ∧ i ∉ Y

/-- If every passing set contains i, every index left out of a passing
set has a strictly smaller value. Otherwise it could replace i. -/
private theorem essential (must : ¬ CanOmit x k v i)
    (nd : Y.Nodup) (len : Y.length = k) (pass : v < (↑(Y.map x).sum : Int)) :
    i ∈ Y ∧ ∀ t, t ∉ Y → x t < x i := by
  have yi : i ∈ Y := Decidable.byContradiction fun miss => must ⟨Y, nd, len, pass, miss⟩
  refine ⟨yi, ?_⟩
  intro t ht
  have ti : i ≠ t := fun e => ht (e ▸ yi)
  have fresh : t ∉ Y.erase i := fun h => ht (List.mem_of_mem_erase h)
  apply Decidable.byContradiction
  intro ge
  apply must
  refine ⟨t :: Y.erase i, List.nodup_cons.mpr ⟨fresh, nd.erase i⟩,
    (List.perm_cons_erase yi).length_eq.symm.trans len, ?_, ?_⟩
  · rw [cut_sum yi x] at pass
    rw [List.map_cons, List.sum_cons]
    omega
  · exact fun h => (List.mem_cons.mp h).elim ti nd.not_mem_erase

private theorem forced_cover (st : Arena c z R h k d u v E i j A s)
    (less : ∀ t, t ∉ Y → other c z t < other c z i) : E ⊆ A ++ Y := by
  intro t ht
  apply List.mem_append.mpr
  by_cases ta : t ∈ A
  · exact .inl ta
  right
  apply Decidable.byContradiction
  intro ty
  have ti : t ≠ i := fun e => st.frame.mi (e ▸ ht)
  have := (st.frame.dom t ht).1
  have := st.jump.small t ti ta
  have := st.jump.low
  have lt := less t ty
  unfold other at lt
  omega

/-- Pair a passing witness before the transfer with one after it.
If a witness omits i, keep it. If i is essential and the witnesses must
change, replacing j by i in the later witness gives an earlier one. -/
theorem prior_pair (st : Arena c z R h k d u v E i j A s)
    (hw : Feasible c R w) (tr : Transfer j i z w)
    (p0 : AboveN (other c z) k v) (p1 : AboveN (other c w) k v) :
    ∃ Y Z, Prior c z w k v E A i j Y Z := by
  have move := Batch.comp_transfer tr st.hz hw
  by_cases easy : CanOmit (other c z) k v i
  · obtain ⟨Y, nd, len, pass, mi⟩ := easy
    have delta := transfer_sum move nd
    rw [ite_eq_right mi] at delta
    exact ⟨Y, Y, nd, len, pass, nd, len, by omega, fun _ ht _ => ht,
      fun _ ht _ => ht, fun hi => False.elim (mi hi)⟩
  have same (Y : List (Fin m)) (nd : Y.Nodup) (len : Y.length = k)
      (before : v < (↑(Y.map (other c z)).sum : Int))
      (after : v < (↑(Y.map (other c w)).sum : Int)) :
      ∃ Y Z, Prior c z w k v E A i j Y Z :=
    ⟨Y, Y, nd, len, before, nd, len, after, fun _ ht _ => ht, fun _ ht _ => ht,
      fun _ => forced_cover st (essential easy nd len before).2⟩
  obtain ⟨Y, yd, yl, yp⟩ := p0
  obtain ⟨yi, less⟩ := essential easy yd yl yp
  by_cases yj : j ∈ Y
  · have delta := transfer_sum move yd
    rw [ite_eq_left yj, ite_eq_left yi] at delta
    exact same Y yd yl yp (by omega)
  obtain ⟨Z, zd, zl, zp⟩ := p1
  have delta := transfer_sum move zd
  by_cases zi : i ∈ Z
  · rw [ite_eq_left zi] at delta
    have bound : (if j ∈ Z then 1 else 0) ≤ 1 := by split <;> omega
    exact same Z zd zl (by omega) zp
  rw [ite_eq_right zi] at delta
  have zj : j ∈ Z := by
    apply Decidable.byContradiction
    intro miss
    rw [ite_eq_right miss] at delta
    exact easy ⟨Z, zd, zl, by omega, zi⟩
  have nd : (i :: Z.erase j).Nodup :=
    List.nodup_cons.mpr ⟨fun e => zi (List.mem_of_mem_erase e), zd.erase j⟩
  have len : (i :: Z.erase j).length = k := (List.perm_cons_erase zj).length_eq.symm.trans zl
  have pass : v < (↑((i :: Z.erase j).map (other c z)).sum : Int) := by
    rw [ite_eq_left zj, cut_sum zj (other c z)] at delta
    rw [List.map_cons, List.sum_cons]
    have := less j yj
    omega
  refine ⟨i :: Z.erase j, Z, nd, len, pass, zd, zl, zp, ?_, ?_,
    fun _ => forced_cover st (essential easy nd len pass).2⟩
  · intro t ht ti
    exact List.mem_of_mem_erase ((List.mem_cons.mp ht).resolve_left ti)
  · intro t ht tj
    exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne tj).mpr ht)

end Transfers.Dimension
