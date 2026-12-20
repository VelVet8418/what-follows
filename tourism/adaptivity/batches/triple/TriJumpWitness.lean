import TriJumpForce

/-!
# A second-row witness at the original failure

Simultaneous failure would give a guard with only two positions. At a
single crossing, remove the recipient and any shared zero entries from
the second-row witness before moving companions. Only the original
table is used in these exchanges.
-/

namespace Transfers.Triple.Jump

variable {m R t b d e : Nat} {c z w x y r : Row m} {u v : Int}
  {A E Y K C G D L M U W Q : List (Fin m)} {i j g f p a h : Fin m}

theorem second_before (s : Setup c R d u v E p L) (bd : Batch.Boundary p L i j)
    (hz : Feasible c R z) (hw : Feasible c R w) (tr : Transfer j i z w)
    (jump : Cross c z 3 u i j A t) (yes : PassN c 3 3 u v w) :
    AboveN (other c z) 3 v := by
  apply Classical.byContradiction
  intro no
  obtain ⟨B, t', cross⟩ := extract_cross (other_feasible hw) (Batch.comp_transfer tr hz hw) no yes.2
  rcases Nat.le_total (c i) (c j) with order | order
  · have := cross.len
    have := cross.cap
    have guard : Guard c z v i j B := .joint cross.nd (by omega) cross.mj cross.mi order (by omega)
    have := (forced s bd hz jump guard).1
    omega
  · have := jump.len
    have := jump.cap
    have guard : Guard c (other c z) u j i A := .joint jump.nd (by omega) jump.mj jump.mi
      order (by rw [other_other hz]; omega)
    have := (forced (s.reverse hz) bd.swap (other_feasible hz) cross guard).1
    omega

theorem omit_recipient (s : Setup c R d u v E p L) (bd : Batch.Boundary p L i j)
    (jump : Cross c z 3 u i j A t) (yes : AboveN (other c z) 3 v) :
    ∃ Y : List (Fin m), Y.Nodup ∧ Y.length = 3 ∧ i ∉ Y ∧ v < (↑(Y.map (other c z)).sum : Int) := by
  obtain ⟨Y, nd, len, pass⟩ := yes
  by_cases yi : i ∈ Y
  · obtain ⟨a, ae, miss⟩ := untouched (Q := A ++ Y.erase i) s.nd (by
      rw [List.length_append, List.length_erase_of_mem yi]
      have := jump.len
      have := s.five
      omega)
    rw [List.mem_append, not_or] at miss
    have ai : a ≠ i := fun eq => (s.jump bd).1 (eq ▸ ae)
    have := s.dom a ae i (s.jump bd).1
    have := jump.small a ai miss.1
    have := jump.low
    have le : other c z i ≤ other c z a := by unfold other; omega
    refine ⟨a :: Y.erase i, List.nodup_cons.mpr ⟨miss.2, nd.erase i⟩,
      (List.perm_cons_erase yi).length_eq.symm.trans len,
      fun e => (List.mem_cons.mp e).elim ai.symm nd.not_mem_erase, ?_⟩
    have := swap_sum yi a (other c z)
    omega
  exact ⟨Y, nd, len, yi, pass⟩

/-- Bound the recursion by the number of shared positions. -/
private theorem clean_aux (s : Setup c R d u v E p L) (bd : Batch.Boundary p L i j)
    (jump : Cross c z 3 u i j A t) (nd : Y.Nodup) (len : Y.length = 3)
    (miss : i ∉ Y) (pass : v < (↑(Y.map (other c z)).sum : Int))
    (n : Nat) (count : (Y.filter (fun k => decide (k ∈ A))).length ≤ n) :
    ∃ W : List (Fin m), W.Nodup ∧ W.length = 3 ∧ i ∉ W ∧ v < (↑(W.map (other c z)).sum : Int) ∧
      ∀ k ∈ A, k ∈ W → 0 < other c z k := by
  induction n generalizing Y with
  | zero =>
    refine ⟨Y, nd, len, miss, pass, ?_⟩
    intro k ka ky
    have := List.length_pos_of_mem (show k ∈ Y.filter (fun b => decide (b ∈ A)) by simp [ka, ky])
    omega
  | succ n ih =>
    by_cases pos : ∀ k ∈ A, k ∈ Y → 0 < other c z k
    · exact ⟨Y, nd, len, miss, pass, pos⟩
    obtain ⟨a, ha, ya, zero⟩ : ∃ a ∈ A, a ∈ Y ∧ other c z a = 0 := by
      apply Classical.byContradiction
      intro none
      exact pos fun a ha ya => Nat.pos_of_ne_zero (fun eq => none ⟨a, ha, ya, eq⟩)
    obtain ⟨h, hh, fresh⟩ := spare s (A := A) (by have := jump.len; omega)
      (Nat.le_of_eq len) ha (by simp [ya])
    obtain ⟨he, hy⟩ := mem_rest.mp hh
    have hi : h ≠ i := fun eq => (s.jump bd).1 (eq ▸ he)
    have clean := List.nodup_cons.mpr
      ⟨fun e => hy (List.mem_of_mem_erase e), nd.erase a⟩
    have li : (h :: Y.erase a).length = 3 := (List.perm_cons_erase ya).length_eq.symm.trans len
    have mi : i ∉ h :: Y.erase a := fun e =>
      (List.mem_cons.mp e).elim hi.symm (fun hit => miss (List.mem_of_mem_erase hit))
    apply ih clean li mi
    · have := swap_sum ya h (other c z)
      omega
    · have eq := ((List.perm_cons_erase ya).filter (fun k => decide (k ∈ A))).length_eq
      simp [ha] at eq
      simp [fresh]
      omega

theorem clean_witness (s : Setup c R d u v E p L) (bd : Batch.Boundary p L i j)
    (jump : Cross c z 3 u i j A t) (yes : AboveN (other c z) 3 v) :
    ∃ W : List (Fin m), W.Nodup ∧ W.length = 3 ∧ i ∉ W ∧ v < (↑(W.map (other c z)).sum : Int) ∧
      ∀ k ∈ A, k ∈ W → 0 < other c z k := by
  obtain ⟨Y, nd, len, miss, pass⟩ := omit_recipient s bd jump yes
  exact clean_aux s bd jump nd len miss pass _ (Nat.le_refl _)

#print axioms second_before
#print axioms clean_witness

end Transfers.Triple.Jump
