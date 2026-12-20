import TriJumpWitness

/-!
# Normalizing a rank-three boundary transfer

The minimum at the original crossing is the new recipient level. The
specified-witness theorem keeps the original list itself whenever each
shared column still has room. The general theorem chooses a witness
that already passed at the original failure.
-/

namespace Transfers.Triple

variable {m R t d : Nat} {c z w : Row m} {u v : Int}
  {A E L W : List (Fin m)} {i j p : Fin m}

namespace Jump

private theorem realize (s : Setup c R d u v E p L) (bd : Batch.Boundary p L i j)
    (hz : Feasible c R z) (jump : Cross c z 3 u i j A t)
    (ae : A ⊆ E) (nd : W.Nodup) (len : W.length = 3) (we : W ⊆ E)
    (away : ∀ k ∈ A, k ∉ W) (pass : v < (↑(W.map (other c z)).sum : Int))
    (low : z i = t) : Normal c R u v E p L A W z t := by
  have pos := jump.pos
  have small := jump.small j (s.jump bd).2.2.symm jump.mj
  have room := jump.room
  obtain ⟨h, hh, sum, cp, ch, location⟩ :
      ∃ h ∈ L, z p + z h = z i + z j ∧ t + 1 ≤ c p ∧ z j ≤ c h ∧ (i = p ∨ i = h) := by
    rcases bd with ⟨rfl, hj⟩ | ⟨rfl, hi⟩
    · exact ⟨j, hj, rfl, by omega, hz.1 j, .inl rfl⟩
    · have := s.low i hi
      exact ⟨i, hi, Nat.add_comm _ _, by omega, by omega, .inr rfl⟩
  have ph := (s.lp hh).symm
  obtain ⟨x, hx, xp, xh, off⟩ := fill_pair (r := z) (s := t + 1) (t := z j - 1) hz
    (show [p, h].Nodup by simp [ph]) (List.Perm.refl _)
    (fun _ _ => rfl) (by simp) cp (by omega) (by simp; omega)
  have same (k) (hk : k ∈ E) : x k = z k :=
    off k (s.ep hk) (fun eq => s.disj hk (eq.symm ▸ hh))
  have cap := jump.cap
  have size := jump.len
  refine ⟨⟨jump.nd, nd, by omega, len, ae, we, away, by omega, jump.high, by omega,
    fun k _ => hz.1 k, cp⟩, x, hx, fun k hk => same k (ae hk), xp, ?_, ?_, h, hh, by omega⟩
  · intro k kp ka
    by_cases kh : k = h
    · rw [kh]
      omega
    have ki : k ≠ i := fun eq => location.elim
      (fun ip => kp (eq.trans ip)) (fun ih => kh (eq.trans ih))
    rw [off k kp kh]
    exact jump.small k ki ka
  · have fixed (k) (hk : k ∈ W) : other c x k = other c z k :=
      congrArg (c k - ·) (same k (we hk))
    rw [List.map_congr_left fixed]
    exact pass

private theorem place (s : Setup c R d u v E p L) (bd : Batch.Boundary p L i j)
    (hz : Feasible c R z) (jump : Cross c z 3 u i j A t)
    (ae : A ⊆ E) (nd : W.Nodup) (len : W.length = 3) (we : W ⊆ E)
    (away : ∀ k ∈ A, k ∉ W) (pass : v < (↑(W.map (other c z)).sum : Int)) :
    ∃ α, Normal c R u v E p L A W α t := by
  by_cases low : z i = t
  · exact ⟨z, realize s bd hz jump ae nd len we away pass low⟩
  obtain ⟨a, ha, za⟩ := List.mem_map.mp jump.att
  have hit := (List.mem_cons.mp ha).resolve_left (fun eq => low (eq ▸ za))
  have fit := Nat.le_trans (hz.1 i) (s.dom a (ae hit) i (s.jump bd).1)
  obtain ⟨x, hx, cross, xi, _, off⟩ := swap_peak hz jump (s.jump bd).2.2.symm hit fit
    (Nat.le_trans (Nat.le_of_eq za) jump.low)
  have fixed (k) (hk : k ∈ W) : other c x k = other c z k :=
    congrArg (c k - ·) (off k (fun eq => (s.jump bd).1 (eq ▸ we hk))
      (fun eq => away a hit (eq ▸ hk)))
  exact ⟨x, realize s bd hx cross ae nd len we away
    (by rw [List.map_congr_left fixed]; exact pass) (xi.trans za)⟩

end Jump

/-- Keep the given witness, even if some of its entries must be freed
by moving their companion roles to other columns. -/
theorem normalize_given (s : Setup c R d u v E p L) (bd : Batch.Boundary p L i j)
    (hz : Feasible c R z) (_hw : Feasible c R w) (_tr : Transfer j i z w)
    (cross : Cross c z 3 u i j A t) (nd : W.Nodup) (len : W.length = 3)
    («omit» : i ∉ W) (pass : v < (↑(W.map (other c z)).sum : Int))
    (positive : ∀ a ∈ A, a ∈ W → 0 < other c z a) :
    ∃ A' α, Normal c R u v E p L A' W α t := by
  have guard : Jump.Guard c z v i j W := .marked nd len «omit» pass
  have we := (Jump.forced s bd hz cross guard).2
  obtain ⟨x, B, hx, jump, gx, be, xi, kept⟩ := Jump.locate s bd hz cross guard
  have shared (k) (hk : k ∈ B) (kw : k ∈ W) : x i + 1 < x k ∧ 0 < other c x k := by
    obtain ⟨big, old, same⟩ := kept k hk kw
    rw [xi, other, same]
    exact ⟨by omega, positive k old kw⟩
  have away := Jump.disjoint s bd hx jump gx len we shared
  have test : v < (↑(W.map (other c x)).sum : Int) := by
    cases gx with
    | joint _ size => omega
    | marked _ _ _ good => exact good
  exact ⟨B, Jump.place s bd hx jump be nd len we away test⟩

theorem normalize_cross (s : Setup c R d u v E p L) (bd : Batch.Boundary p L i j)
    (hz : Feasible c R z) (hw : Feasible c R w) (tr : Transfer j i z w)
    (cross : Cross c z 3 u i j A t) (yes : PassN c 3 3 u v w) :
    ∃ W A' α, Normal c R u v E p L A' W α t ∧ v < (↑(W.map (other c z)).sum : Int) := by
  have prior := Jump.second_before s bd hz hw tr cross yes
  obtain ⟨W, nd, len, miss, pass, positive⟩ := Jump.clean_witness s bd cross prior
  obtain ⟨B, α, normal⟩ := normalize_given s bd hz hw tr cross nd len miss pass positive
  exact ⟨W, B, α, normal, pass⟩

theorem normalize (s : Setup c R d u v E p L) (bd : Batch.Boundary p L i j)
    (hz : Feasible c R z) (hw : Feasible c R w) (tr : Transfer j i z w)
    (fail : ¬ AboveN z 3 u) (yes : PassN c 3 3 u v w) :
    ∃ A t W A' α, Cross c z 3 u i j A t ∧ Normal c R u v E p L A' W α t ∧
      v < (↑(W.map (other c z)).sum : Int) := by
  obtain ⟨A, t, cross⟩ := Jump.extract_cross hw tr fail yes.1
  obtain ⟨W, B, α, n, pass⟩ := normalize_cross s bd hz hw tr cross yes
  exact ⟨A, t, W, B, α, cross, n, pass⟩

#print axioms normalize_given
#print axioms normalize_cross
#print axioms normalize

end Transfers.Triple
