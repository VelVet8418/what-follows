import DimCover

/-!
# Permuting a block of values

Only the first row needs symmetry if the entire block witnesses the
second-row threshold. Equal capacities instead preserve both multisets.
-/

namespace Transfers.Dimension

variable {m : Nat} {c x y : Row m} {R h k s : Nat} {u v : Int}
  {V A : List (Fin m)}

theorem partition_by (na : A.Nodup) (nv : V.Nodup) (sub : A ⊆ V) :
    (A ++ free V A).Perm V := by
  have nd : (A ++ free V A).Nodup := List.nodup_append.mpr
    ⟨na,free_nd nv,fun _ ha _ hf eq => (mem_free.mp hf).2 (eq ▸ ha)⟩
  apply (List.perm_ext_iff_of_nodup nd nv).mpr
  intro i
  by_cases ia : i ∈ A
  · simp [ia,sub ia]
  simp [ia]

/-- V has the same multiset, and everything off V is fixed. -/
structure Rearranged (V : List (Fin m)) (x y : Row m) : Prop where
  vals : (V.map y).Perm (V.map x)
  off : ∀ i, i ∉ V → y i = x i

theorem Rearranged.symm (r : Rearranged V x y) : Rearranged V y x :=
  ⟨r.vals.symm,fun i hi => (r.off i hi).symm⟩

theorem Rearranged.peak (r : Rearranged V x y) (nv : V.Nodup) (above : AboveN x h u) :
    AboveN y h u := by
  obtain ⟨T,nd,len,gt⟩ := above
  let I := seen V T
  let J := free T V
  have split : (I ++ J).Perm T := List.filter_append_perm (fun i => decide (i ∈ V)) T
  have ni : I.Nodup := seen_nd nd
  have sub : I ⊆ V := fun {_} h => (mem_seen.mp h).2
  have sorted := r.vals.trans ((partition_by ni nv sub).symm.map x)
  rw [List.map_append] at sorted
  obtain ⟨P,Q,p,eq,_⟩ := split_values sorted
  have sz : P.length = I.length := by simpa using congrArg List.length eq
  have same : J.map y = J.map x := List.map_congr_left
    (fun i hi => r.off i (mem_free.mp hi).2)
  have subP : P ⊆ V := fun {_} h => p.subset (List.mem_append.mpr (.inl h))
  have np := (List.nodup_append.mp (p.nodup_iff.mpr nv)).1
  refine ⟨P ++ J,List.nodup_append.mpr
    ⟨np,free_nd nd,fun i hi j hj e => (mem_free.mp hj).2 (e ▸ subP hi)⟩,?_,?_⟩
  · rw [List.length_append,sz,← List.length_append,split.length_eq,len]
  · rw [List.map_append,eq,same,← List.map_append,(split.map x).sum_nat]
    exact gt

theorem Rearranged.feasible (r : Rearranged V x y) (nv : V.Nodup)
    (hx : Feasible c R x) (fit : ∀ i ∈ V, y i ≤ c i) : Feasible c R y := by
  refine ⟨?_,(total_eq_of_partial_sum nv r.off r.vals.sum_nat).trans hx.2⟩
  intro i
  by_cases hi : i ∈ V
  · exact fit i hi
  rw [r.off i hi]
  exact hx.1 i

def Stable (c : Row m) (R : Nat) (f : Row m → Bool) (V : List (Fin m)) (x : Row m) : Prop :=
  ∀ y, Rearranged V x y → Feasible c R y ∧ f y = f x

theorem constant_stable (nv : V.Nodup) (same : ∀ i ∈ V, c i = s)
    (hx : Feasible c R x) : Stable c R (voteN c h k u v) V x := by
  intro y r
  have pair : Rearranged V (other c x) (other c y) := by
    refine ⟨?_,fun i h => congrArg (c i - ·) (r.off i h)⟩
    have eq (z : Row m) : V.map (other c z) = (V.map z).map (s - ·) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro i hi
      simp [other,same i hi]
    rw [eq,eq]
    exact r.vals.map _
  constructor
  · apply r.feasible nv hx
    intro i hi
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp (r.vals.subset (List.mem_map_of_mem (f := y) hi))
    rw [← eq,same i hi,← same a ha]
    exact hx.1 a
  rw [Bool.eq_iff_iff,voteN_true,voteN_true]
  exact ⟨fun hs => ⟨r.symm.peak nv hs.1,pair.symm.peak nv hs.2⟩,
         fun hs => ⟨r.peak nv hs.1,pair.peak nv hs.2⟩⟩

theorem witness_stable (nv : V.Nodup) (len : V.length = k)
    (fit : ∀ a ∈ V, ∀ b ∈ V, x a ≤ c b) (hx : Feasible c R x)
    (big : v < (↑(V.map (other c x)).sum : Int)) :
    Stable c R (voteN c h k u v) V x := by
  intro y r
  have hy : Feasible c R y := by
    apply r.feasible nv hx
    intro b hb
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp (r.vals.subset (List.mem_map_of_mem (f := y) hb))
    exact eq ▸ fit a ha b hb
  have left : AboveN (other c x) k v := ⟨V,nv,len,big⟩
  have right : AboveN (other c y) k v := by
    have := r.vals.sum_nat
    have := mass_other_sum (x := x) (c := c) (U := V) (fun a _ => hx.1 a)
    have := mass_other_sum (x := y) (c := c) (U := V) (fun a _ => hy.1 a)
    exact ⟨V,nv,len,by omega⟩
  refine ⟨hy,?_⟩
  rw [Bool.eq_iff_iff,voteN_true,voteN_true]
  exact ⟨fun hs => ⟨r.symm.peak nv hs.1,left⟩,fun hs => ⟨r.peak nv hs.1,right⟩⟩

end Transfers.Dimension
