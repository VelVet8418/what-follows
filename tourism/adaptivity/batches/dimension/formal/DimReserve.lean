import DimSupportMove

/-!
# A donor at the last position

The block B has a distinguished position i. The values on S ⊆ B fit
everywhere on S, including a possible extra unit at the final slot.
Values on B outside S stay fixed and can donate a unit.
-/

namespace Transfers.Dimension

variable {m : Nat} {c z x y : Row m} {R h k d : Nat} {u v : Int}
  {O Y J Q : List (Fin m)} {i j a b : Fin m}


variable {B S A C : List (Fin m)} {n : Nat}

def reserve (z : Row m) (i : Fin m) (S : List (Fin m)) : List Nat :=
  (S.erase i).map z

structure Pool (c z : Row m) (i : Fin m) (B S : List (Fin m)) : Prop where
  nd : B.Nodup
  sub : S ⊆ B
  ns : S.Nodup
  mem : i ∈ S
  pos : ∀ a ∈ B, 0 < z a
  fit : ∀ a ∈ B, z a ≤ c a
  small : ∀ a ∈ S, z a ≤ z i + 1
  room : ∀ a ∈ S, z i + 1 ≤ c a
  big : ∀ a ∈ B, a ∉ S → 2 ≤ z a

structure Served (c z x : Row m) (i : Fin m) (B S Q : List (Fin m)) (n : Nat) : Prop where
  supplies : Supplies S Q (reserve z i S ++ [n]) x
  fixed : ∀ a, a ∉ S → x a = z a
  pos : ∀ a ∈ B, 0 < x a
  fit : ∀ a ∈ B, x a ≤ c a
  mass : (B.map x).sum + z i = (B.map z).sum + n
  kept : ∀ a ∈ B, a ≠ i → ∃ b ∈ B, x b = z a
  donor : ¬ B ⊆ Q → (2 ≤ n ∨ S ⊆ Q) → ∃ a ∈ B, a ∉ Q ∧ 2 ≤ x a

namespace Pool

variable (g : Pool c z i B S)
include g

theorem len : S.length = (reserve z i S).length + 1 := by
  have := (List.perm_cons_erase g.mem).length_eq
  simpa [reserve] using this

theorem serve (nq : Q.Nodup) (lo : 0 < n) (hi : n ≤ z i + 1) :
    ∃ x, Served c z x i B S Q n := by
  obtain ⟨a,T,x,pm,sup,eq,xa,last,off⟩ := supply_last z g.ns nq g.len n
  have inT (b) (hb : b ∈ T) : b ∈ S := pm.subset (List.mem_cons_of_mem a hb)
  have tail (b) (hb : b ∈ T) : ∃ t ∈ S.erase i, z t = x b :=
    List.mem_map.mp (show x b ∈ reserve z i S from
      eq ▸ List.mem_map_of_mem (f := x) hb)
  refine ⟨x,sup,off,?_,?_,?_,?_,?_⟩
  · intro b hb
    by_cases bs : b ∈ S
    · rcases List.mem_cons.mp (pm.symm.subset bs) with h | ht
      · rw [h,xa]
        exact lo
      obtain ⟨t,h,e⟩ := tail b ht
      rw [← e]
      exact g.pos t (g.sub (List.mem_of_mem_erase h))
    rw [off b bs]
    exact g.pos b hb
  · intro b hb
    by_cases bs : b ∈ S
    · apply Nat.le_trans _ (g.room b bs)
      rcases List.mem_cons.mp (pm.symm.subset bs) with h | ht
      · rw [h,xa]
        exact hi
      obtain ⟨t,h,e⟩ := tail b ht
      rw [← e]
      exact g.small t (List.mem_of_mem_erase h)
    rw [off b bs]
    exact g.fit b hb
  · have split := partition_by g.ns g.nd g.sub
    have same : (free B S).map x = (free B S).map z :=
      List.map_congr_left fun b hb => off b (mem_free.mp hb).2
    rw [← (split.map x).sum_nat,← (split.map z).sum_nat,List.map_append,
      List.map_append,same,List.sum_append,List.sum_append,← (pm.map x).sum_nat,
      ((List.perm_cons_erase g.mem).map z).sum_nat,List.map_cons,List.map_cons,
      List.sum_cons,List.sum_cons,eq,xa,reserve]
    omega
  · intro b hb bi
    by_cases bs : b ∈ S
    · have hz : z b ∈ T.map x := by
        rw [eq,reserve]
        exact List.mem_map_of_mem ((List.mem_erase_of_ne bi).mpr bs)
      obtain ⟨t,ht,e⟩ := List.mem_map.mp hz
      exact ⟨t,g.sub (inT t ht),e⟩
    exact ⟨b,hb,off b bs⟩
  · intro hidden large
    by_cases done : S ⊆ Q
    · have ex : ∃ b ∈ B, b ∉ Q := by
        apply Classical.byContradiction
        intro all
        exact hidden fun {b} hb => Decidable.byContradiction fun miss => all ⟨b,hb,miss⟩
      obtain ⟨b,hb,bq⟩ := ex
      have bs : b ∉ S := fun h => bq (done h)
      exact ⟨b,hb,bq,by rw [off b bs]; exact g.big b hb bs⟩
    exact ⟨a,g.sub (pm.subset List.mem_cons_self),fun h => done (last h),
      by rw [xa]; exact large.resolve_right done⟩

end Pool

theorem Served.reply (s : Served c z x i B S Q n) (e : Q = A ++ a :: C)
    (ha : a ∈ S) (t : Nat)
    (same : (seen S A).length = (reserve z i S).length → n = t) :
    x a = offer S (reserve z i S ++ [t]) A := by
  rw [s.supplies.reply e ha]
  by_cases short : (seen S A).length < (reserve z i S).length
  · unfold offer
    rw [List.getElem?_append_left short,List.getElem?_append_left short]
  by_cases eq : (seen S A).length = (reserve z i S).length
  · rw [same eq]
  have large (w : Nat) : (reserve z i S ++ [w]).length ≤ (seen S A).length := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  unfold offer
  rw [List.getElem?_eq_none (large n), List.getElem?_eq_none (large t)]

end Transfers.Dimension
