import BJumpCost

/-!
# Both rows cannot fail on the boundary

Order the two endpoints so every variable position can serve as the
recipient. At most one position has capacity too small for the donor.
If two exclusions really cost two positions, one extra question can be
forced by moving the first companion or by a later transfer.
-/

namespace Transfers.Batch.JumpRule

variable {m : Nat} {c z w : Row m} {R d e : Nat} {u v : Int}
  {E L G : List (Fin m)} {p i j a h : Fin m}

private theorem both_bound (s : Setup c R d u v E p L)
    (jump : Jump c R u E z i j a) (both : Both c z v i j h)
    (ng : G.Nodup) (free : ∀ k ∈ G, k ∈ E ∧ k ≠ h)
    (fits : a ∈ G → z a ≤ z i + 1)
    (extra : Extra c z v i a h (i :: j :: G) e) : G.length + 1 + e ≤ d := by
  let V := i :: j :: G
  have ig : i ∉ G := fun hit => jump.mi (free i hit).1
  have jg : j ∉ G := fun hit => jump.mj (free j hit).1
  have hg : h ∉ G := fun hit => (free h hit).2 rfl
  have nd : V.Nodup := by simp [V, jump.ij, ig, jg, ng]
  have mh : h ∉ V := by simp [V, both.hi, both.hj, hg]
  have big (k) (hk : k ∈ V) (ki : k ≠ i) : c j ≤ c k := by
    rcases List.mem_cons.mp ((List.mem_cons.mp hk).resolve_left ki) with rfl | kg
    · exact Nat.le_refl _
    · exact s.dom k (free k kg).1 j jump.mj
  have room (k) (hk : k ∈ V) : z i + 1 ≤ c k := by
    by_cases ki : k = i
    · rw [ki]
      exact jump.room
    · exact Nat.le_trans jump.room (Nat.le_trans both.order (big k hk ki))
  have prof : Profile z i a V (G.map z) := by
    by_cases ag : a ∈ G
    · refine .inr ⟨by simp [V, ag], fits ag, (G.erase a).map z,
        (List.perm_cons_erase ag).map z, ?_⟩
      intro n hn
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hn
      obtain ⟨ka, kg⟩ := ng.mem_erase_iff.mp hk
      exact jump.small k (fun e => ig (e ▸ kg)) ka
    · refine .inl ⟨by simp [V, jump.ai, jump.aj, ag], ?_⟩
      intro n hn
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hn
      exact jump.small k (fun e => ig (e ▸ hk)) (fun e => ag (e ▸ hk))
  have finish (g f : Fin m) (U : List (Fin m)) (perm : (g :: f :: U).Perm V)
      (r : Row m) (vals : (U.map r).Perm (G.map z)) (off : ∀ k, k ∉ V → r k = z k)
      (fi : f ≠ i) : ForkN c R (vote c u v) V e r g f := by
    have mg := perm.mem_iff.mp List.mem_cons_self
    have mf := perm.mem_iff.mp (List.mem_cons_of_mem g List.mem_cons_self)
    have high := big f mf fi
    have uv : U ⊆ V := fun {_} hk => perm.mem_iff.mp (by simp [hk])
    have sum : (V.map z).sum = z i + z j + (U.map r).sum := by
      rw [vals.sum_nat]
      simp [V, Nat.add_assoc]
    obtain ⟨x, y, t, pair⟩ := complete jump nd perm off List.mem_cons_self (.refl V)
      id mg room (.refl U) uv (fun _ hk hn => False.elim (hn hk)) (prof.reorder vals)
      jump.pos (jump.small j jump.ij.symm jump.aj.symm) (Nat.le_trans (jump.hz.1 j) high) sum
    have pass : Above (other c y) v := by
      refine ⟨f, h, fun eq => mh (eq ▸ mf), ?_⟩
      have := (pair.off h mh).2
      have := pair.yf
      have := jump.pos
      have := jump.hz.1 j
      have test := both.pass
      unfold other at test ⊢
      omega
    rcases charge jump pair.hx pair.hy mg pair.gt pair.fixed pair.xg pair.yg pair.xt pair.yt
      pair.small pair.off pass extra with ⟨hx, hy, ne, rest⟩ | ⟨hy, hx, ne, rest⟩
    · exact ⟨x, y, hx, hy, ne, pair.answers, rest⟩
    · exact ⟨y, x, hy, hx, ne, fun k kg kf => (pair.answers k kg kf).symm, rest⟩
  have bound : V.length + e ≤ d + 1 := by
    apply schedule_pairN (z := z) (L := G.map z) s.ok nd (by simp [V])
    intro g f U perm r vals off
    by_cases fi : f = i
    · have clear := (List.nodup_cons.mp (perm.nodup_iff.mpr nd)).1
      have gi : g ≠ i := fun eq => clear (by simp [eq, fi])
      obtain ⟨x, y, hx, hy, ne, away, rest⟩ := finish f g U
        ((List.Perm.swap g f U).trans perm) r vals off gi
      exact ⟨x, y, hx, hy, ne, fun k kg kf => away k kf kg, rest⟩
    · exact finish g f U perm r vals off fi
  simp only [V, List.length_cons] at bound
  omega

private theorem no_joint (s : Setup c R d u v E p L)
    (jump : Jump c R u E z i j a) (both : Both c z v i j h) : False := by
  obtain ⟨G, nd, mem, count, tight⟩ := pool s a h
  have free (k) (hk : k ∈ G) : k ∈ E ∧ k ≠ h :=
    ⟨((mem k).mp hk).1, ((mem k).mp hk).2.2⟩
  have ag : a ∉ G := fun hit => ((mem a).mp hit).2.1 rfl
  have base := both_bound s jump both nd free (fun hit => False.elim (ag hit)) no_extra
  obtain ⟨ha, hh, ah⟩ := tight (by omega)
  by_cases fits : z a ≤ z i + 1
  · have extended (k) (hk : k ∈ a :: G) : k ∈ E ∧ k ≠ h := by
      rcases List.mem_cons.mp hk with rfl | hG
      · exact ⟨ha, ah⟩
      · exact free k hG
    have more := both_bound s jump both (List.nodup_cons.mpr ⟨ag, nd⟩)
      extended (fun _ => fits) no_extra
    rw [List.length_cons] at more
    omega
  · have bonus : Extra c z v i a h (i :: j :: G) 1 := by
      intro _
      have hg : h ∉ G := fun hit => ((mem h).mp hit).2.2 rfl
      have := jump.small h both.hi ah.symm
      have := Nat.le_trans jump.room (s.dom h hh i jump.mi)
      exact ⟨rfl, by simp [jump.ai, jump.aj, ag], by simp [both.hi, both.hj, hg],
        ah, .inl ⟨by omega, by omega, by omega⟩⟩
    have more := both_bound s jump both nd free (fun hit => False.elim (ag hit)) bonus
    omega

/-- The second row must already pass at the earlier endpoint. -/
theorem second_before (s : Setup c R d u v E p L) (bd : Boundary p L i j)
    (jump : Jump c R u E z i j a) (hw : Feasible c R w)
    (tr : Transfer j i z w) (pass : Pass c u v w) : Above (other c z) v := by
  apply Classical.byContradiction
  intro no
  have rev := s.reverse jump.hz
  obtain ⟨h, otherJump⟩ := jump_at_cap rev bd.swap (other_feasible jump.hz)
    (other_feasible hw) (comp_transfer tr jump.hz hw) no pass.2
  rcases Nat.le_total (c i) (c j) with order | order
  · have := otherJump.cap
    exact no_joint s jump (h := h) ⟨order, otherJump.aj, otherJump.ai, by omega⟩
  · have := jump.cap
    apply no_joint rev otherJump (h := a)
    refine ⟨order, jump.aj, jump.ai, ?_⟩
    rw [other_other jump.hz]
    omega

#print axioms second_before

end Transfers.Batch.JumpRule
