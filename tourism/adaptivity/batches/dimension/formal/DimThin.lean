import DimHeavy
import DimLow
import DimValues

/-!
# The overlap forced by the size assumption
-/

namespace Transfers.Dimension

open Transfers.One

variable {m : Nat}

structure Corner (c z w : Row m) (R h k d : Nat) (u v : Int) (E : List (Fin m))
    (i j : Fin m) (A : List (Fin m)) (s : Nat) (Y Z G U W : List (Fin m)) : Prop where
  lim : Limit c R h k d u v
  sh : Solo c z w R h k d u v E i j A s Y Z G U W
  ranks : h ≤ k
  exactCount : d = G.length + U.length + 1
  cover : (G ++ U ++ Y).Perm E
  fixed : ∀ a ∈ A, a ∉ U → z a = s

variable {c z w : Row m} {R h k d s : Nat} {u v : Int}
  {E A Y Z G U W : List (Fin m)} {i j : Fin m}

/-- The counting argument before the dimension restriction is used. -/
theorem corner_facts (short : d < h)
    (sh : Solo c z w R h k d u v E i j A s Y Z G U W) :
    h ≤ k ∧ d = G.length + U.length + 1 ∧ (G ++ U ++ Y).Perm E ∧
    ∀ a ∈ A, a ∉ U → z a = s := by
  have light : W = [] ∨ ∃ a ∈ W, z a < s := by
    by_cases nil : W = []
    · exact .inl nil
    right
    apply Classical.byContradiction
    intro no
    exact sh.heavy_of_short short (.inr ⟨nil,fun a h => Nat.le_of_not_gt fun lt => no ⟨a,h,lt⟩⟩)
  let small := fun a : Fin m => decide (z a ≤ z i + 1)
  let K := U.filter small
  let T := U.filter (fun a => !small a)
  let C := free A K
  let F := C.filter (fun a => decide (s < z a))
  have pm : (K ++ T).Perm U := List.filter_append_perm small U
  obtain ⟨nk,nt,dis⟩ := List.nodup_append.mp (pm.nodup_iff.mpr sh.parts.nu)
  have ku : K ⊆ U := fun {_} h => (List.mem_filter.mp h).1
  have ka : K ⊆ A := fun {a} h => ((sh.parts.u a).mp (ku h)).2.1
  have split : (K ++ C).Perm A := partition_by nk sh.st.jump.nd ka
  have ch : Choice z i A U K C :=
    ⟨split,ku,fun _ h => of_decide_eq_true (List.mem_filter.mp h).2⟩
  have nf : F.Nodup := List.filter_sublist.nodup (free_nd sh.st.jump.nd)
  have fc : F ⊆ C := fun {_} h => (List.mem_filter.mp h).1
  have high (a) (ha : a ∈ F) : s < z a := of_decide_eq_true (List.mem_filter.mp ha).2
  have tf : T ⊆ F := by
    intro a ha
    have cond : a ∈ U ∧ z i + 1 < z a := by simpa [T,small] using ha
    have ac : a ∈ C := mem_free.mpr
      ⟨((sh.parts.u a).mp cond.1).2.1,fun h => dis a h a ha rfl⟩
    have := sh.st.jump.low
    exact List.mem_filter.mpr ⟨ac,decide_eq_true (by omega)⟩
  have strict : G.length + K.length + F.length < d := by
    apply Nat.lt_of_not_ge
    intro large
    exact sh.low ch nf fc high large light
  have size := sh.sized.2
  have len := pm.length_eq
  rw [List.length_append] at len
  have := nt.length_le_of_subset tf
  have eq := same_size nt tf (by omega)
  have count : d = G.length + U.length + 1 := by omega
  have nd := sh.st.frame.nd
  have sub : E ⊆ G ++ U ++ Y := by
    intro a ha
    by_cases ay : a ∈ Y <;> by_cases aa : a ∈ A <;>
      simp [sh.parts.g,sh.parts.u,ha,ay,aa]
  have := nd.length_le_of_subset sub
  rw [List.length_append,List.length_append] at this
  have := sh.pre.len
  have := sh.st.count
  refine ⟨by omega,count,(same_size nd sub
    (by rw [List.length_append,List.length_append]; omega)).symm,?_⟩
  intro a ha miss
  have ac : a ∈ C := mem_free.mpr ⟨ha,fun h => miss (ku h)⟩
  have le : z a ≤ s := by
    apply Nat.le_of_not_gt
    intro large
    have af : a ∈ F := List.mem_filter.mpr ⟨ac,decide_eq_true large⟩
    exact miss (List.mem_filter.mp (eq.symm.subset af)).1
  exact Nat.le_antisymm le (sh.st.jump.high a ha)

theorem to_corner (lim : Limit c R h k d u v)
    (sh : Solo c z w R h k d u v E i j A s Y Z G U W) :
    Corner c z w R h k d u v E i j A s Y Z G U W := by
  obtain ⟨le, count, cover, fixed⟩ := corner_facts (lim.short sh.st.frame).1 sh
  exact ⟨lim, sh, le, count, cover, fixed⟩

namespace Corner

variable (p : Corner c z w R h k d u v E i j A s Y Z G U W)
include p

theorem inE : Y ⊆ E := fun {_} h => p.cover.subset (List.mem_append.mpr (.inr h))

theorem avoids : i ∉ Y ∧ j ∉ Y :=
  ⟨fun h => p.sh.st.frame.mi (p.inE h),fun h => p.sh.st.frame.mj (p.inE h)⟩

theorem spareW : ∃ a, a ∈ W := by
  have n := p.sh.sized.1
  have := p.exactCount
  exact List.exists_mem_of_ne_nil W (by intro e; rw [e,List.length_nil] at n; omega)

theorem overlap (a) (ha : a ∈ seen Y A) : z a = s := by
  obtain ⟨aa,ay⟩ := mem_seen.mp ha
  exact p.fixed a aa (fun h => ((p.sh.parts.u a).mp h).2.2 ay)

theorem lowY (a) (ha : a ∈ Y) : z a ≤ s := by
  by_cases aa : a ∈ A
  · exact Nat.le_of_eq (p.overlap a (mem_seen.mpr ⟨aa,ha⟩))
  exact p.sh.small a ((p.sh.parts.w a).mpr ⟨p.inE ha,aa,ha⟩)

theorem roomY (a) (ha : a ∈ Y) : s+1 ≤ c a :=
  Nat.le_trans (Nat.succ_le_succ p.sh.st.jump.low)
    (Nat.le_trans p.sh.st.jump.room (p.sh.st.frame.dom a (p.inE ha)).1)

theorem geometry :
    G.length + 1 ≤ (seen Y A).length ∧
    ((seen Y A).length = 1 → G = [] ∧ m = h + k ∧
      (i :: j :: (E ++ free A E)).Perm (List.finRange m)) := by
  have nd := p.sh.st.jump.nd
  have sub : A ⊆ seen Y A ++ U ++ free A E := by
    intro a ha
    by_cases ae : a ∈ E <;> by_cases ay : a ∈ Y <;>
      simp [p.sh.parts.u,ha,ae,ay]
  have lenA := nd.length_le_of_subset sub
  rw [List.length_append,List.length_append] at lenA
  have f := p.sh.st.frame
  have tail : (E ++ free A E).Nodup := List.nodup_append.mpr
    ⟨f.nd,free_nd nd,fun a ha b hb eq => (mem_free.mp hb).2 (eq ▸ ha)⟩
  have ndall : (i :: j :: (E ++ free A E)).Nodup := by
    have ii := p.sh.st.jump.mi
    have jj := p.sh.st.jump.mj
    simp [f.ij,f.mi,f.mj,ii,jj,tail]
  have size := nodup_size ndall
  rw [List.length_cons,List.length_cons,List.length_append] at size
  have lenE := p.cover.length_eq
  rw [List.length_append,List.length_append,p.sh.pre.len] at lenE
  have := p.sh.st.jump.len
  have := p.lim.small
  refine ⟨by omega,?_⟩
  intro one
  exact ⟨List.length_eq_zero_iff.mp (by omega),by omega,
    same_size ndall (fun {_} _ => List.mem_finRange _)
      (by rw [List.length_cons,List.length_cons,List.length_append,List.length_finRange]; omega)⟩

end Corner

end Transfers.Dimension
