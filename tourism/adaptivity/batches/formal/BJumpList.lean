import BJumpCore

/-!
# A list of replies with a marked donor

The companion, when movable, is the first ordinary reply. The order of
all other ordinary replies is fixed before the play begins. The answer
at j depends only on the reserved last value.
-/

namespace Transfers.Batch

open JumpRule

variable {m : Nat} {c z r x y : Row m} {R b : Nat} {u : Int}
  {E M : List (Fin m)} {i j a g f t : Fin m}

private theorem prepare_list (jump : Jump c R u E z i j a)
    (nd : M.Nodup) (mi : i ∈ M) (fits : a ∈ M → z a ≤ z i + 1)
    (size : 2 + (if a ∈ M then 1 else 0) ≤ M.length) :
    ∃ P : List Nat, ∃ last, M.length = P.length + 2 ∧
      (M.map z).sum = z i + P.sum + last ∧ last ≤ min (z i) (z a) ∧ Profile z i a M P := by
  let G := (M.erase i).erase a
  have count : M.length = G.length + 1 + (if a ∈ M then 1 else 0) ∧
      (M.map z).sum = z i + (G.map z).sum + (if a ∈ M then z a else 0) := by
    have first := List.perm_cons_erase mi
    by_cases ha : a ∈ M
    · have second := List.perm_cons_erase (nd.mem_erase_iff.mpr ⟨jump.ai, ha⟩)
      have perm : M.Perm (i :: a :: G) := first.trans (second.cons i)
      rw [perm.length_eq, (perm.map z).sum_nat]
      simp [ha, Nat.add_comm, Nat.add_left_comm]
    · have absent : a ∉ M.erase i := fun e => ha (List.mem_of_mem_erase e)
      rw [first.length_eq, (first.map z).sum_nat]
      simp [G, List.erase_of_not_mem absent, ha]
  have long : 0 < (G.map z).length := by rw [List.length_map]; omega
  obtain ⟨P, last, perm, _⟩ := split_last _ long
  have len := perm.length_eq
  have sum := perm.sum_nat
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
    List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero] at len sum
  have bound (n : Nat) (hn : n ∈ P ++ [last]) : n ≤ min (z i) (z a) := by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (perm.mem_iff.mp hn)
    obtain ⟨ka, hk⟩ := (nd.erase i).mem_erase_iff.mp hk
    exact jump.small k (nd.mem_erase_iff.mp hk).1 ka
  have limit := bound last (by simp)
  have small := fun n (hn : n ∈ P) => bound n (List.mem_append.mpr (.inl hn))
  by_cases ha : a ∈ M
  · simp only [ite_eq_left ha] at count
    refine ⟨z a :: P, last, ?_, ?_, limit, .inr ⟨ha, fits ha, P, .refl _, small⟩⟩
    · rw [List.length_cons]
      omega
    · rw [List.sum_cons]
      omega
  · simp only [ite_eq_right ha] at count
    exact ⟨P, last, by omega, by omega, limit, .inl ⟨ha, small⟩⟩

private theorem as_list (h : Filled c z r R b i a M (j :: M) x y g f t)
    (hf : f ∈ j :: M) (donor : x j ≤ z j ∧ y j ≤ z j) : ListEnds c z R i j a M x y g t :=
  ⟨h.hx, h.hy, h.mg, h.gt, h.fixed, h.moved, h.xg, h.yg, h.xt, h.yt, h.small, h.off,
    donor, f, hf, h.step⟩

/-- Play the list rule, leaving the second-row test open. A later proof
can use either endpoint for an additional question. -/
theorem list_rule (jump : Jump c R u E z i j a) (nd : M.Nodup)
    (mi : i ∈ M) (mj : j ∉ M) (room : ∀ k ∈ M, z i + 1 ≤ c k)
    (fits : a ∈ M → z a ≤ z i + 1)
    (size : 2 + (if a ∈ M then 1 else 0) ≤ M.length) :
    Plays (j :: M) z (fun x y => ∃ g t, ListEnds c z R i j a M x y g t) := by
  obtain ⟨P, last, len, mass, bound, prof⟩ := prepare_list jump nd mi fits size
  let reply := if last = 0 then z j - 1 else z j
  let donor := if last = 0 then 1 else last
  have all := List.nodup_cons.mpr ⟨mj, nd⟩
  have inc := List.mem_cons_of_mem j mi
  have sub : M ⊆ j :: M := List.subset_cons_of_subset _ (.refl M)
  have fixed (ma : a ∉ M) : a ∉ j :: M := by simp [jump.aj, ma]
  have low := jump.small j jump.ij.symm jump.aj.symm
  have pos := jump.pos
  have cj := jump.hz.1 j
  apply play_marked (L := P) (a := last) (reply := reply) nd mj len
  · intro g U loc r vals off
    have perm := (List.Perm.swap j g U).trans (loc.cons j)
    have mg := loc.mem_iff.mp List.mem_cons_self
    have um : U ⊆ M := fun {_} hk => loc.mem_iff.mp (List.mem_cons_of_mem _ hk)
    have eq : ((j :: M).map z).sum = z i + z j + (U.map r).sum := by
      rw [List.map_cons, List.sum_cons, mass, vals.sum_nat, List.sum_append]
      simp only [List.sum_cons, List.sum_nil]
      omega
    obtain ⟨x, y, t, pair⟩ := complete jump all perm
      (fun k hk => off k (fun e => hk (List.mem_cons_of_mem _ e))) inc sub fixed mg room
      (.refl U) um (fun _ h e => False.elim (e h)) ((prof.append_last bound).reorder vals)
      pos low cj eq
    have := pair.xf
    have := pair.yf
    exact ⟨x, y, ⟨g, t, as_list pair List.mem_cons_self (by omega)⟩, pair.answers⟩
  · intro g f U loc r vals rj off
    have perm : (g :: f :: j :: U).Perm (j :: M) :=
      ((List.Perm.swap j f U).cons g).trans ((List.Perm.swap j g (f :: U)).trans (loc.cons j))
    have mg := loc.mem_iff.mp List.mem_cons_self
    have mf := loc.mem_iff.mp (List.mem_cons_of_mem g List.mem_cons_self)
    have um : U ⊆ M := fun {_} hk => loc.mem_iff.mp (by simp [hk])
    have data : r j ≤ z j ∧ 0 < donor ∧ donor ≤ min (z i) (z a) ∧
        donor + r j = z j + last := by
      rw [rj]
      by_cases zero : last = 0 <;> simp [reply, donor, zero] <;> omega
    obtain ⟨le, positive, limit, balance⟩ := data
    have extra (k) (hk : k ∈ j :: U) (ku : k ∉ U) :
        r k ≤ min (z i) (z a) ∧ r k ≤ c k := by
      rw [(List.mem_cons.mp hk).resolve_right ku]
      omega
    have eq : ((j :: M).map z).sum = z i + donor + ((j :: U).map r).sum := by
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, mass, vals.sum_nat]
      omega
    have space := room f mf
    obtain ⟨x, y, t, pair⟩ := complete jump all perm off inc sub fixed mg room
      (List.subset_cons_of_subset _ (.refl U)) um extra (prof.reorder vals)
      positive limit (by omega) eq
    have js := pair.answers j (fun e => mj (e.symm ▸ mg)) (fun e => mj (e.symm ▸ mf))
    exact ⟨x, y, ⟨g, t, as_list pair (sub mf) (by omega)⟩, pair.answers⟩

#print axioms list_rule

end Transfers.Batch
