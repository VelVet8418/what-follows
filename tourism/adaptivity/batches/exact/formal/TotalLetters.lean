import TotalForce

/-!
# A two-list lower bound with fewer unit positions

On the all-zero first reply, vary the missed seven as well as the
lower position. This forces every seven and every two. If all units
are also read, the remaining budget excludes the six and every three.
They can then carry a passing pair on the very same reply.
-/
namespace Transfers.ExactTotal.Family
variable {m n : Nat} {f : Family m} {i j l : Fin m} {x : Row m}
  {I Q : List (Fin m)}

structure Reply (f : Family m) (I Q : List (Fin m)) (x : Row m) : Prop where
  sub : I ⊆ Q
  low : Q.length < f.cost
  cheap : Q.length < f.shortCost
  spare : Q.length + 3 ≤ m
  cert : ∀ y, f.OK y → f.Yes y → Agree I y x → f.Forces y Q

def Cheap (f : Family m) (I : List (Fin m)) := ∀ x, f.OK x → ∃ Q, f.Reply I Q x

theorem heavy_list (r : f.Reply I Q x) (high : f.H ⊆ Q) (tail : f.T ⊆ Q) : False := by
  have payment := disjoint_length f.nh f.nt (fun _ h => f.high_tail h) high tail
  rw [H,T,List.length_append,List.length_append,List.length_cons,List.length_nil] at payment
  have := r.cheap
  unfold shortCost at this
  omega

theorem sevens (h : f.Cheap I) (seen : f.A ⊆ I) : False := by
  obtain ⟨o,ho⟩ := f.o_pos
  obtain ⟨j,hj,last⟩ : ∃ j ∈ f.M, j ∈ I → f.M ⊆ I := by
    by_cases missing : ∃ j ∈ f.M, j ∉ I
    · obtain ⟨j,hj,no⟩ := missing
      exact ⟨j,hj,fun e => False.elim (no e)⟩
    exact ⟨o,f.inM.mpr (.inr ho),fun _ {_} e =>
      Decidable.byContradiction fun no => missing ⟨_,e,no⟩⟩
  obtain ⟨ok,yes⟩ := f.main_pair hj
  obtain ⟨Q,r⟩ := h _ ok
  have base := (main_hit hj (r.cert _ ok yes (fun _ _ => rfl)) r.spare).1
  have high : f.H ⊆ Q := by
    intro i hi
    rcases f.inH.mp hi with a | e
    · exact r.sub (seen a)
    rw [e]; exact base
  have mid : f.M ⊆ Q := by
    intro i hi
    by_cases asked : i ∈ I
    · exact r.sub asked
    have miss : j ∉ I := fun e => asked (last e hi)
    obtain ⟨ok',yes'⟩ := f.main_pair hi
    have agree : Agree I (pair f.b 6 i 2) (pair f.b 6 j 2) := by
      intro z hz
      have zi : z ≠ i := fun e => asked (e ▸ hz)
      have zj : z ≠ j := fun e => miss (e ▸ hz)
      simp [pair,zi,zj]
    exact (main_hit hi (r.cert _ ok' yes' agree) r.spare).2
  exact Nat.not_le_of_gt r.low (all_active high mid)

theorem all_tail (h : f.Cheap I) (ha : i ∈ f.A) (miss : i ∉ I)
    (tail : f.T ⊆ I) : False := by
  obtain ⟨o,ho⟩ := f.o_pos
  have accept (p) (hp : p ∈ f.H) : f.OK (pair p 6 o 2) ∧ f.Yes (pair p 6 o 2) :=
    f.good_pair hp (f.ot ho) (by decide) (f.high hp).1 (by rw [f.co _ ho]; decide)
  obtain ⟨Q,r⟩ := h _ (accept i (f.ha ha)).1
  apply heavy_list r _ (fun _ e => r.sub (tail e))
  intro p hp
  by_cases seen : p ∈ I
  · exact r.sub seen
  obtain ⟨ok,yes⟩ := accept p hp
  have same : Agree I (pair p 6 o 2) (pair i 6 o 2) := by
    intro z hz
    have zi : z ≠ i := fun e => miss (e ▸ hz)
    have zp : z ≠ p := fun e => seen (e ▸ hz)
    simp [pair,zi,zp]
  have ne : p ≠ o := fun eq => f.high_tail hp (eq.symm ▸ f.ot ho)
  exact required ok (r.cert _ ok yes same) r.spare ne (by rw [left]; decide)
    (by rw [right ne]; decide) (by rw [left,right ne])

private theorem must_read (ha : i ∈ f.A) (hl : l ∈ f.L) (hole : l ∉ Q)
    (seen : i ∈ Q) (cert : f.Forces (f.alt i l) Q) : f.C ⊆ Q := by
  intro j hj
  apply Decidable.byContradiction
  intro miss
  have ne : i ≠ j := fun e => miss (e ▸ seen)
  have ok : f.OK (pair i 7 j 1) := by
    refine ⟨?_,pair_sum ne 7 1⟩
    intro p
    by_cases pi : p = i
    · rw [pi,left,f.ca _ ha]; decide
    by_cases pj : p = j
    · rw [pj,right ne]; exact (f.caps _).1
    rw [off pi pj]; omega
  have same : Agree Q (f.alt i l) (pair i 7 j 1) := by
    intro p hp
    have pj : p ≠ j := fun e => miss (e ▸ hp)
    have pl : p ≠ l := fun e => hole (e ▸ hp)
    simp [alt,pair,pj,pl,f.cl l hl]
  have bound := capacity ok (cert _ ok same) ne (by rw [left,right ne])
  have := f.center hj
  rw [f.ca i ha] at bound
  omega

theorem silent (h : f.Cheap I) (ha : i ∈ f.A) (mi : i ∉ I)
    (tail : j ∈ f.T) (mj : j ∉ I) : False := by
  obtain ⟨Q,r⟩ := h _ (f.alt_good ha tail).1
  have zero (p) (hp : p ∈ I) : f.alt i j p = 0 :=
    off (fun e => mi (e ▸ hp)) (fun e => mj (e ▸ hp))
  have alt_cert (a) (aa : a ∈ f.A) (ma : a ∉ I) (l) (tl : l ∈ f.T) (ml : l ∉ I) :
      f.Forces (f.alt a l) Q := by
    obtain ⟨ok,yes⟩ := f.alt_good aa tl
    apply r.cert _ ok yes
    intro p hp
    rw [zero p hp]
    exact off (fun e => ma (e ▸ hp)) (fun e => ml (e ▸ hp))
  have high : f.A ⊆ Q := by
    intro a aa
    by_cases seen : a ∈ I
    · exact r.sub seen
    exact (alt_hit aa tail (alt_cert a aa seen j tail mj) r.spare).1
  have twos : f.O ⊆ Q := by
    intro o ho
    by_cases seen : o ∈ I
    · exact r.sub seen
    exact (alt_hit ha (f.ot ho) (alt_cert i ha mi o (f.ot ho) seen) r.spare).2 ho
  by_cases hidden : ∃ l ∈ f.L, l ∉ Q
  · obtain ⟨l,hl,hole⟩ := hidden
    have cert := alt_cert i ha mi l (f.lt hl) (fun e => hole (r.sub e))
    have core := must_read ha hl hole (high ha) cert
    have sub : f.active ⊆ Q :=
      fun _ e => (List.mem_append.mp e).elim (fun hc => core hc) (fun ho => twos ho)
    have len := f.nactive.length_le_of_subset sub
    rw [f.lenA] at len
    exact Nat.not_le_of_gt r.low len
  have all : f.T ⊆ Q := by
    intro p hp
    rcases f.inT.mp hp with ho | hl
    · exact twos ho
    exact Decidable.byContradiction fun hole => hidden ⟨p,hl,hole⟩
  have base : f.b ∉ Q := by
    intro seen
    apply heavy_list r _ all
    intro p hp
    rcases f.inH.mp hp with a | e
    · exact high a
    rw [e]; exact seen
  obtain ⟨z,hz⟩ := f.z_pos
  have miss : z ∉ Q := by
    intro seen
    have nz : (z :: f.A).Nodup := List.nodup_cons.mpr
      ⟨fun hz' => f.hm (f.ha hz') (f.inM.mpr (.inl hz)),f.na⟩
    have out (p) (hp : p ∈ z :: f.A) : p ∉ f.T := by
      rcases List.mem_cons.mp hp with rfl | a
      · exact f.ct (f.zc hz)
      exact f.high_tail (f.ha a)
    have incl : z :: f.A ⊆ Q :=
      fun _ e => (List.mem_cons.mp e).elim (fun eq => eq.symm ▸ seen) (fun a => high a)
    have bound := disjoint_length nz f.nt out incl all
    rw [List.length_cons,T,List.length_append] at bound
    have := r.cheap
    unfold shortCost at this
    omega
  have middle := f.inM.mpr (.inl hz)
  obtain ⟨ok,yes⟩ := f.main_pair middle
  have cert : f.Forces (pair f.b 6 z 2) Q := by
    apply r.cert _ ok yes
    intro p hp
    rw [zero p hp]
    have seen := r.sub hp
    exact off (fun e => base (e ▸ seen)) (fun e => miss (e ▸ seen))
  exact base (main_hit middle cert r.spare).1

theorem batch_lower (ok : TwoBatchAtMost f.c 8 f.vote n) : f.price ≤ n := by
  apply Nat.le_of_not_gt
  intro cheap
  have depth := tree_lower (adaptive_of_two_batch ok)
  have := f.enough
  have low : n < f.cost ∧ n < f.shortCost := by
    unfold price at cheap
    split at cheap <;> omega
  obtain ⟨I,works⟩ := two_batch_iff.mp ok
  have h : f.Cheap I := by
    intro x hx
    obtain ⟨q,len,decide⟩ := works x hx
    refine ⟨I ++ q,fun _ e => List.mem_append.mpr (.inl e),by rw [List.length_append]; omega,
      by rw [List.length_append]; omega,by rw [List.length_append]; omega,?_⟩
    intro y hy yes ay z hz same
    have az : Agree I z x := fun i hi =>
      (same i (List.mem_append.mpr (.inl hi))).symm.trans (ay i hi)
    exact (decide y z hy hz ay az (fun _ e => same _ (List.mem_append.mpr (.inr e)))).symm.trans yes
  by_cases first : ∃ i ∈ f.A, i ∉ I
  · obtain ⟨i,ha,miss⟩ := first
    by_cases next : ∃ j ∈ f.T, j ∉ I
    · obtain ⟨j,hj,hole⟩ := next
      exact silent h ha miss hj hole
    exact all_tail h ha miss fun j hj => Decidable.byContradiction fun hole => next ⟨j,hj,hole⟩
  exact sevens h fun i hi => Decidable.byContradiction fun hole => first ⟨i,hi,hole⟩

#print axioms silent
#print axioms batch_lower

end Transfers.ExactTotal.Family
