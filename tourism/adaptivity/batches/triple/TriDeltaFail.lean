import TriJump
import TriUpper

/-!
# An excess unit in the witness triple

The first-row peak may move inside the prefix. Only companions strictly
larger than t+1 need to keep their original positions. Returning t+1 to
the boundary does not lower the second peak.
-/

namespace Transfers.Triple.Delta

variable {m R t d k q : Nat} {c z w x y r α β γ : Row m} {u v : Int}
  {A E Y B C G D L M U W Q X P : List (Fin m)} {i j g f p a h : Fin m}
  {S T : List Nat}

private theorem at_boundary (s : Setup c R d u v E p L) (up : Upper c R d u v E p L)
    (n : Normal c R u v E p L A W α t) (hx : Feasible c R x)
    (cut : One.Cut x 3 t (u + 1) X) (inX : X ⊆ p :: E)
    (px : p ∈ X) (xp : x p = t + 1) (fixed : ∀ k ∈ A, t + 1 < α k → x k = α k)
    (over : (W.map x).sum = K c v W + 1) (tail : (L.map x).sum < H c L t) :
    ¬ AboveN (other c x) 3 v := by
  intro pass
  obtain ⟨j, hj, room⟩ := Batch.h_donor tail
  have jp := s.lp hj
  have jx : j ∉ X := fun hit => (List.mem_cons.mp (inX hit)).elim jp (s.outside hj)
  obtain ⟨z, hz, tr⟩ := Batch.move_unit hx jp.symm (by omega) (by omega)
  have zp : z p = t := by have := tr.loss; omega
  have eq : Agree E z x := (Batch.transfer_agree tr s.mp (s.outside hj)).symm
  have be (k) (hk : k ∈ X.erase p) : k ∈ E :=
    (List.mem_cons.mp (inX (List.mem_of_mem_erase hk))).resolve_left (cut.nd.mem_erase_iff.mp hk).1
  have same (k) (hk : k ∈ X.erase p) := eq k (be k hk)
  have cross : Cross c z 3 u p j (X.erase p) t := by
    refine ⟨cut.nd.erase _, (List.perm_cons_erase px).length_eq.symm.trans cut.len,
      cut.nd.not_mem_erase, fun hit => jx (List.mem_of_mem_erase hit), by rw [tr.gain]; omega,
      by rw [zp]; exact n.room, ?_, by simp [zp], Nat.le_of_eq zp.symm, ?_, ?_⟩
    · rw [List.map_congr_left same]
      have cap := cut.cap
      rw [Batch.list_mass x px] at cap
      omega
    · intro k hk
      rw [same k hk]
      exact cut.high k (List.mem_of_mem_erase hk)
    · intro k kp no
      by_cases kj : k = j
      · rw [kj, tr.gain]
        omega
      rw [← tr.off k kp kj]
      exact cut.low k (fun h => no ((List.mem_erase_of_ne kp).mpr h))
  have back : Transfer j p z x :=
    ⟨jp, tr.gain, tr.loss, fun k kj kp => (tr.off k kp kj).symm⟩
  obtain ⟨Y, _, _, otherNormal, yes⟩ :=
    normalize_cross s (.inl ⟨rfl, hj⟩) hz hx back cross ⟨cut.passes, pass⟩
  have miss (k) (hk : k ∈ A) (large : t + 1 < α k) : k ∉ Y := by
    intro ky
    have := Batch.cell_le_mass z ky
    have := up.k_le_t otherNormal
    have := witness_mass hz yes
    have := (eq k (n.ae hk)).trans (fixed k hk large)
    omega
  have perm := up.unique n otherNormal.wd otherNormal.lw otherNormal.we miss
    (otherNormal.eligible s)
  have sum := witness_mass hz yes
  have unchanged : W.map z = W.map x := List.map_congr_left fun a ha => eq a (n.we ha)
  rw [(perm.map z).sum_nat, unchanged] at sum
  have sameK : K c v Y = K c v W := by unfold K; rw [(perm.map c).sum_nat]
  omega

/-- Move the larger first-row entry to the smaller capacity. A witness
meeting both positions keeps its sum. If it uses only the smaller
capacity, it can use the other position instead. -/
private theorem preserve (hx : Feasible c R x) (hy : Feasible c R y)
    (pg : p ≠ g) (cap : c p ≤ c g) (low : x p ≤ x g)
    (yp : y p = x g) (yg : y g = x p) (off : ∀ a, a ≠ p → a ≠ g → y a = x a)
    (pass : AboveN (other c x) 3 v) : AboveN (other c y) 3 v := by
  obtain ⟨Y, nd, len, yes⟩ := pass
  have same (k) (kp : k ≠ p) (kg : k ≠ g) : other c y k = other c x k :=
    congrArg (c k - ·) (off k kp kg)
  by_cases py : p ∈ Y
  · by_cases gy : g ∈ Y
    · have clear (k) (hk : k ∈ (Y.erase p).erase g) : y k = x k := by
        obtain ⟨kg, hit⟩ := (nd.erase p).mem_erase_iff.mp hk
        exact off k (nd.mem_erase_iff.mp hit).1 kg
      have ge := nd.mem_erase_iff.mpr ⟨pg.symm, gy⟩
      have eq : (Y.map y).sum = (Y.map x).sum := by
        rw [Batch.list_mass x py, Batch.list_mass y py, Batch.list_mass x ge,
          Batch.list_mass y ge, List.map_congr_left clear]
        omega
      have := sum_other hx Y
      have := sum_other hy Y
      exact ⟨Y, nd, len, by omega⟩
    have clear (k) (hk : k ∈ Y.erase p) : other c y k = other c x k :=
      same k (nd.mem_erase_iff.mp hk).1 (fun e => gy (e ▸ List.mem_of_mem_erase hk))
    refine ⟨g :: Y.erase p, List.nodup_cons.mpr
      ⟨fun h => gy (List.mem_of_mem_erase h), nd.erase _⟩,
      (List.perm_cons_erase py).length_eq.symm.trans len, ?_⟩
    rw [Batch.list_mass _ py] at yes
    rw [List.map_cons, List.sum_cons, List.map_congr_left clear]
    have le : other c x p ≤ other c y g := by unfold other; omega
    omega
  refine ⟨Y, nd, len, ?_⟩
  have le (k) (hk : k ∈ Y) : other c x k ≤ other c y k := by
    by_cases kg : k = g
    · rw [kg]
      unfold other
      omega
    exact Nat.le_of_eq (same k (fun e => py (e ▸ hk)) kg).symm
  have := mass_sum_le le
  omega

private def exchange (p g k : Fin m) := if k = p then g else if k = g then p else k

private theorem exchange_twice (p g k : Fin m) : exchange p g (exchange p g k) = k := by
  by_cases pg : p = g
  · subst g
    by_cases kp : k = p <;> simp [exchange, kp]
  by_cases kp : k = p
  · subst k
    simp [exchange, Ne.symm pg]
  by_cases kg : k = g
  · subst k
    simp [exchange, kp]
  simp [exchange, kp, kg]

private theorem exchange_cut (cut : One.Cut x 3 t (u + 1) X) (inX : X ⊆ p :: E)
    (gx : g ∈ X) (pg : p ≠ g) (yp : y p = x g) (yg : y g = x p)
    (off : ∀ a, a ≠ p → a ≠ g → y a = x a) :
    ∃ Z, One.Cut y 3 t (u + 1) Z ∧ Z ⊆ p :: E ∧ p ∈ Z := by
  let σ := exchange p g
  have rev (k) : σ (σ k) = k := exchange_twice _ _ _
  have vals (k) : y (σ k) = x k := by
    by_cases kp : k = p
    · simp [σ, exchange, kp, yg]
    by_cases kg : k = g
    · simp [σ, exchange, kg, pg.symm, yp]
    simp [σ, exchange, kp, kg, off k kp kg]
  refine ⟨X.map σ, ?_, ?_, List.mem_map.mpr ⟨g, gx, by simp [σ, exchange, pg.symm]⟩⟩
  · refine ⟨?_, by rw [List.length_map, cut.len], ?_, ?_, ?_⟩
    · exact List.Pairwise.map σ (fun a b ne eq =>
        ne (by simpa only [rev] using congrArg σ eq)) cut.nd
    · have same : y ∘ σ = x := funext vals
      rw [List.map_map, same]
      exact cut.cap
    · intro k hk
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hk
      rw [vals]
      exact cut.high _ ha
    · intro k hk
      have miss : σ k ∉ X := fun h => hk (List.mem_map.mpr ⟨_, h, rev k⟩)
      have eq := vals (σ k)
      rw [rev] at eq
      rw [eq]
      exact cut.low _ miss
  · intro k hk
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hk
    unfold σ exchange
    split
    · exact inX gx
    split
    · exact List.mem_cons_self
    exact inX ha

/-- The failure criterion also holds after moving the companion roles. -/
theorem failure (s : Setup c R d u v E p L) (up : Upper c R d u v E p L)
    (n : Normal c R u v E p L A W α t) (hx : Feasible c R x)
    (cut : One.Cut x 3 t (u + 1) X) (inX : X ⊆ p :: E)
    (gx : g ∈ X) (xg : x g = t + 1) (gc : g ∉ W) (xp : x p ≤ t + 1)
    (fixed : ∀ k ∈ A, t + 1 < α k → x k = α k)
    (over : (W.map x).sum = K c v W + 1) (tail : (L.map x).sum < H c L t) :
    ¬ AboveN (other c x) 3 v := by
  by_cases pg : p = g
  · subst g
    exact at_boundary s up n hx cut inX gx xg fixed over tail
  have ge := (List.mem_cons.mp (inX gx)).resolve_left (Ne.symm pg)
  have cap := s.high g ge
  have := n.room
  obtain ⟨y, hy, yp, yg, off⟩ := Jump.switch hx pg (by omega) (by omega)
  obtain ⟨Z, cy, inc, hit⟩ := exchange_cut cut inX gx pg yp yg off
  have kept (k) (hk : k ∈ A) (large : t + 1 < α k) : y k = α k := by
    have old := fixed k hk large
    have kg : k ≠ g := by intro eq; subst k; omega
    exact (off k (n.ap s hk) kg).trans old
  have sameW (k) (hk : k ∈ W) : y k = x k :=
    off k (n.wp s hk) (fun e => gc (e ▸ hk))
  have sameL (k) (hk : k ∈ L) : y k = x k :=
    off k (s.lp hk) (fun e => s.disj ge (e ▸ hk))
  intro pass
  exact at_boundary s up n hy cy inc hit (yp.trans xg) kept
    (by rw [List.map_congr_left sameW]; exact over)
    (by rw [List.map_congr_left sameL]; exact tail)
    (preserve hx hy pg cap (by omega) yp yg off pass)

#print axioms failure

end Transfers.Triple.Delta
