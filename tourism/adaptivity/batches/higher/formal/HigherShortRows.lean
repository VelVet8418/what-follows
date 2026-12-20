import HigherFiber

/-!
# The two blocks of the short-prefix play

The ordinary positions have all been filled by companions. The d
positions outside Y in the prefix form O. Among them a movable group B
receives the high recipient value last. The other group W, a subset of Y,
receives a value below the cut last.
-/

namespace Transfers.Higher

open Transfers.Dimension Transfers.One

variable {m : Nat} {c z w x y : Row m} {R h k d s : Nat} {u v : Int}
  {E A Y Z U W K C Q D N X : List (Fin m)} {i j b : Fin m}

structure Ready (c z w : Row m) (R h k d s : Nat) (u v : Int)
    (E A Y Z U W : List (Fin m)) (i j : Fin m) : Prop where
  sh : Solo c z w R h k d u v E i j A s Y Z [] U W
  env : Floor c R h k d s u v (i :: U) Y
  fixed : ∀ a ∈ A, a ∉ U → z a = s
  inE : Y ⊆ E

theorem prepare (pos : ∀ t, 0 < c t) (depth : 2 ≤ d) (short : d < h)
    (sh : Solo c z w R h k d u v E i j A s Y Z [] U W) :
    Ready c z w R h k d s u v E A Y Z U W i j := by
  obtain ⟨order,count,cover,fixed⟩ := corner_facts short sh
  have f := sh.st.frame
  have ye : Y ⊆ E := fun {_} e => cover.subset (List.mem_append.mpr (.inr e))
  have ue : U ⊆ E := fun {a} e => ((sh.parts.u a).mp e).1
  have io : i ∉ U := fun e => f.mi (ue e)
  have nd := List.nodup_cons.mpr ⟨io,sh.parts.nu⟩
  have sep (a) (ha : a ∈ i :: U) : a ∉ Y := by
    rcases List.mem_cons.mp ha with rfl | au
    · exact fun h => f.mi (ye h)
    exact ((sh.parts.u a).mp au).2.2
  refine ⟨sh,?_,fixed,ye⟩
  refine ⟨pos,sh.st.ok,depth,short,order,sh.st.positive,nd,sh.pre.nd,
    by simpa using count.symm,sh.pre.len,sep,?_,j,?_,fun e => f.mj (ye e)⟩
  · intro a ha
    have low := sh.st.jump.low
    have room := sh.st.jump.room
    by_cases ai : a = i
    · subst a
      omega
    have ae : a ∈ E := (List.mem_append.mp ha).elim
      (fun e => ue ((List.mem_cons.mp e).resolve_left ai)) (fun e => ye e)
    have := (f.dom a ae).1
    omega
  intro e
  exact (List.mem_cons.mp e).elim f.ij.symm (fun h => f.mj (ue h))

namespace Ready

variable (r : Ready c z w R h k d s u v E A Y Z U W i j)
include r

theorem jo : j ∉ i :: U := fun e => (List.mem_cons.mp e).elim
  r.sh.st.frame.ij.symm (fun h => r.sh.st.frame.mj ((r.sh.parts.u j).mp h).1)

theorem jY : j ∉ Y := fun h => r.sh.st.frame.mj (r.inE h)

theorem wo (a) (aw : a ∈ W) : a ∉ i :: U :=
  fun h => r.env.sep _ h ((r.sh.parts.w a).mp aw).2.2

theorem core_sum :
    (↑(((i :: U).map z).sum + (h-d)*s) : Int) = u := by
  have sub : U ⊆ A := fun {t} ht => ((r.sh.parts.u t).mp ht).2.1
  have pm := partition_by r.sh.parts.nu r.sh.st.jump.nd sub
  have len := pm.length_eq
  rw [List.length_append] at len
  have := r.sh.st.jump.len
  have ol := r.env.ol
  rw [List.length_cons] at ol
  have out : (free A U).length = h-d := by omega
  have ext (a) (ha : a ∈ free A U) : z a = s :=
    r.fixed a (mem_free.mp ha).1 (mem_free.mp ha).2
  have cap := r.sh.st.jump.cap
  rw [← (pm.map z).sum_nat,List.map_append,List.sum_append,
    List.map_congr_left (g := fun _ => s) ext,List.map_const',List.sum_replicate_nat,out] at cap
  rw [List.map_cons,List.sum_cons,Nat.add_assoc]
  exact cap

theorem mobile : ∃ K C, Choice z i A U K C ∧
    ∀ a ∈ U, a ∉ K → s < z a := by
  let K := U.filter (fun a => decide (z a = s))
  have nk : K.Nodup := List.filter_sublist.nodup r.sh.parts.nu
  have ku : K ⊆ U := fun {_} h => (List.mem_filter.mp h).1
  have ka : K ⊆ A := fun {a} h => ((r.sh.parts.u a).mp (ku h)).2.1
  refine ⟨K,free A K,⟨partition_by nk r.sh.st.jump.nd ka,ku,?_⟩,?_⟩
  · intro a ha
    have eq : z a = s := of_decide_eq_true (List.mem_filter.mp ha).2
    have := r.sh.st.jump.low
    omega
  intro a au ak
  have := r.sh.st.jump.high a ((r.sh.parts.u a).mp au).2.1
  exact Nat.lt_of_le_of_ne this (fun e => ak (List.mem_filter.mpr ⟨au,decide_eq_true e.symm⟩))

theorem values (ch : Choice z i A U K C) (nq : Q.Nodup)
    (pkt : Deal c z x R h k s u v (i :: (K ++ [])) K C W Q D N X [] i j b) :
    (i :: (K ++ [])) ⊆ (i :: U) ∧
    ((i :: U).map x).Perm ((i :: U).map z) := by
  have pool := make_pool r.sh.st r.sh.pre r.sh.parts ch
  have sub : i :: (K ++ []) ⊆ i :: U := by
    simp only [List.append_nil]
    exact List.cons_subset_cons _ ch.sub
  have vals : ((i :: (K ++ [])).map x).Perm ((i :: (K ++ [])).map z) := by
    have pm := ((inOrder_perm pool.nd nq).symm.map x)
    have given := pkt.assigned
    unfold Supplies at given
    rw [given] at pm
    simp only [List.append_nil,List.map_cons] at pm ⊢
    exact pm.trans List.perm_append_comm
  have nk := (List.nodup_append.mp (ch.split.nodup_iff.mpr r.sh.st.jump.nd)).1
  have split : ((i :: (K ++ [])) ++ free U K).Perm (i :: U) := by
    simp only [List.append_nil,List.cons_append]
    exact (partition_by nk r.sh.parts.nu ch.sub).cons i
  have same (a) (ha : a ∈ free U K) : x a = z a := by
    obtain ⟨au,ak⟩ := mem_free.mp ha
    have aa := ((r.sh.parts.u a).mp au).2.1
    exact (pkt.fixed a ((List.mem_append.mp (ch.split.mem_iff.mpr aa)).resolve_left ak)).2
  refine ⟨sub, (split.symm.map x).trans (List.Perm.trans ?_ (split.map z))⟩
  rw [List.map_append,List.map_append,List.map_congr_left same]
  exact vals.append_right _

theorem live (ch : Choice z i A U K C) (nq : Q.Nodup)
    (pkt : Deal c z x R h k s u v (i :: (K ++ [])) K C W Q D N X [] i j b)
    (wx : ∀ a ∈ W, x a ≤ s) (hy : Feasible c R y) (tr : Transfer j b x y)
    (cut : Cut y h s (u+1) X) (yes : voteN c h k u v y = true) :
    Live c y R h k d s u v (i :: U) Y X := by
  obtain ⟨sub,vals⟩ := r.values ch nq pkt
  have bo := sub pkt.stock.member
  refine ⟨hy,cut,yes,?_,?_,?_⟩
  · have delta := transfer_sum tr r.env.nd
    rw [ite_eq_right r.jo,ite_eq_left bo,vals.sum_nat] at delta
    have := r.core_sum
    omega
  · intro a ao
    have ax : s ≤ x a := by
      obtain ⟨e,eo,eq⟩ := List.mem_map.mp
        (vals.subset (List.mem_map_of_mem (f := x) ao))
      rw [← eq]
      rcases List.mem_cons.mp eo with rfl | eu
      · exact r.sh.st.jump.low
      exact r.sh.st.jump.high e ((r.sh.parts.u e).mp eu).2.1
    by_cases ab : a = b
    · subst a
      rw [tr.gain]
      omega
    rw [← tr.off a (fun e => r.jo (e ▸ ao)) ab]
    exact ax
  intro a ay
  have ab : a ≠ b := fun e => r.env.sep _ bo (e ▸ ay)
  rw [← tr.off a (fun e => r.jY (e ▸ ay)) ab]
  by_cases aa : a ∈ A
  · have au : a ∉ U := fun h => ((r.sh.parts.u a).mp h).2.2 ay
    have ak : a ∉ K := fun h => au (ch.sub h)
    have ac := (List.mem_append.mp (ch.split.mem_iff.mpr aa)).resolve_left ak
    rw [(pkt.fixed a ac).2,r.fixed a aa au]
    exact Nat.le_refl _
  exact wx a ((r.sh.parts.w a).mpr ⟨r.inE ay,aa,ay⟩)

end Ready

end Transfers.Higher
