import RouteReserve

/-!
# A common second batch must cover the active prefix

The first list either covers every regular route, or misses a
position where the unobserved deficit can be placed.
-/
namespace Transfers.OrderedGap.Board

variable {m : Nat} {d : Board m} {q Q P : List (Fin m)}

def ShortBranch (d : Board m) (q : List (Fin m)) (x : Row m) :=
  ∃ Q, q ⊆ Q ∧ Q.length < d.cost ∧
    ∀ y, d.OK y → d.Yes y → Agree q y x → d.Forces y Q

private theorem over (short : Q.length < d.cost) (sub : d.active ⊆ Q) : False := by
  have := d.ndActive.length_le_of_subset sub
  rw [d.lenActive] at this
  omega

private theorem spare (r : d.Route P) (short : Q.length < d.cost) (hp : P ⊆ Q)
    (ho : d.O ⊆ Q) : ∃ j ∈ d.L, j ∉ Q := by
  have nd : (P ++ d.outside).Nodup := by
    refine List.nodup_append.mpr ⟨r.nd,d.ndT,?_⟩
    rintro i hi j hj rfl
    exact d.notH hj (r.sub hi)
  obtain ⟨j,hj,miss⟩ := untouched (Q := Q) nd (by
    rw [List.length_append,r.len,outside,List.length_append]
    have := d.lenL
    unfold cost at short
    omega)
  have ht := (List.mem_append.mp hj).resolve_left (fun h => miss (hp h))
  exact ⟨j,(List.mem_append.mp ht).resolve_left (fun h => miss (ho h)),miss⟩

theorem seen_regular (cover : d.Coverage)
    (all : ∀ A, d.Route A → d.Regular A → A ⊆ q)
    (short : ∀ x, d.OK x → d.ShortBranch q x) : False := by
  obtain ⟨P,r,prim,every⟩ := cover
  obtain ⟨j,hj,last⟩ := d.reserve q
  obtain ⟨ok,yes,big,_⟩ := main_pattern r prim hj
  obtain ⟨Q,inc,size,cert⟩ := short _ ok
  have base := cert _ ok yes (fun _ _ => rfl)
  have H : d.H ⊆ Q := by
    intro i hi
    by_cases h : i ∈ P
    · exact required ok yes size base (big i h)
    obtain ⟨A,u,reg,a⟩ := every i hi h
    exact inc (all A u reg a)
  have M : d.middle ⊆ Q := by
    intro i hi
    by_cases h : i ∈ q
    · exact inc h
    have hidden : j ∉ q := fun seen => h (last seen hi)
    obtain ⟨ok',yes',_,tip⟩ := main_pattern r prim hi
    exact required ok' yes' size (cert _ ok' yes' (swap h hidden)) (by rw [tip]; omega)
  apply over size
  intro i h
  rw [active,core,List.append_assoc] at h
  exact (List.mem_append.mp h).elim (fun e => H e) (fun e => M e)

private theorem common {a : Fin m} (miss : a ∉ q) :
    ∃ j ∈ d.outside, ∀ k ∈ d.outside, k ∉ q →
      Agree q (d.altRow P a k) (d.altRow P a j) := by
  by_cases hole : ∃ j ∈ d.outside, j ∉ q
  · obtain ⟨j,hj,hidden⟩ := hole
    refine ⟨j,hj,?_⟩
    intro k _ spare i hi
    have ia : i ≠ a := fun e => miss (e ▸ hi)
    have ij : i ≠ j := fun e => hidden (e ▸ hi)
    have ik : i ≠ k := fun e => spare (e ▸ hi)
    simp [altRow,ia,ij,ik]
  obtain ⟨j,hj⟩ := d.someO
  exact ⟨j,List.mem_append.mpr (.inl hj),fun k hk h => False.elim (hole ⟨k,hk,h⟩)⟩

theorem missed_regular {a : Fin m} (r : d.Route P) (reg : d.Regular P)
    (ha : a ∈ P) (miss : a ∉ q) (short : ∀ x, d.OK x → d.ShortBranch q x) : False := by
  obtain ⟨j,hj,matchRows⟩ := common (d := d) (P := P) miss
  obtain ⟨ok,yes,big,_⟩ := alt_pattern r reg ha hj
  obtain ⟨Q,inc,size,cert⟩ := short _ ok
  have base := cert _ ok yes (fun _ _ => rfl)
  have A : P ⊆ Q := fun {i} h => required ok yes size base (big i h)
  have O : d.O ⊆ Q := by
    intro k hk
    by_cases seen : k ∈ q
    · exact inc seen
    have out : k ∈ d.outside := List.mem_append.mpr (.inl hk)
    obtain ⟨ok',yes',_,tip⟩ := alt_pattern r reg ha out
    exact required ok' yes' size (cert _ ok' yes' (matchRows k out seen))
      (by rw [tip,d.co _ hk]; omega)
  obtain ⟨l,hl,hole⟩ := spare r size A O
  have out : l ∈ d.outside := List.mem_append.mpr (.inr hl)
  obtain ⟨ok',yes',_⟩ := alt_pattern r reg ha out
  have forced := cert _ ok' yes' (matchRows l out (fun h => hole (inc h)))
  apply over size
  intro i hi
  rcases List.mem_append.mp hi with h | h
  · by_cases hit : i ∈ P
    · exact A hit
    exact require_core r reg ha hl hole forced h hit
  exact O h

theorem batch_lower {n : Nat} (cover : d.Coverage)
    (ok : TwoBatchAtMost d.c d.R d.vote n) : d.cost ≤ n := by
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨q,branches⟩ := two_batch_iff.mp ok
  have short (x) (hx : d.OK x) : d.ShortBranch q x := by
    obtain ⟨u,len,good⟩ := branches x hx
    refine ⟨q ++ u,fun _ h => List.mem_append.mpr (.inl h),by rw [List.length_append]; omega,?_⟩
    intro y hy yes first z hz same
    have same' : Agree q z x := by
      intro i h
      exact (same i (List.mem_append.mpr (.inl h))).symm.trans (first i h)
    have eq := good y z hy hz first same' (fun i h => same i (List.mem_append.mpr (.inr h)))
    exact eq.symm.trans yes
  apply seen_regular cover _ short
  intro A r reg i hi
  exact Decidable.byContradiction fun h => missed_regular r reg hi h short

#print axioms seen_regular
#print axioms missed_regular
#print axioms batch_lower

end Transfers.OrderedGap.Board
