import DimTiming
import DimJoint

/-!
# One failed row and two preserved witnesses
-/

namespace Transfers.Dimension

open Transfers.One

variable {m : Nat}

structure Solo (c z w : Row m) (R h k d : Nat) (u v : Int) (E : List (Fin m))
    (i j : Fin m) (A : List (Fin m)) (s : Nat) (Y Z G U W : List (Fin m)) : Prop where
  st : Arena c z R h k d u v E i j A s
  hw : Feasible c R w
  tr : Transfer j i z w
  pre : Prior c z w k v E A i j Y Z
  parts : Parts E A Y G U W

variable {c z w x y : Row m} {R h k d s : Nat} {u v : Int}
variable {E A Y Z G U W K C B Q : List (Fin m)} {i j g : Fin m}

/-- The pool is the old recipient, the movable companions and G. -/
theorem make_pool (st : Arena c z R h k d u v E i j A s)
    (prior : Prior c z w k v E A i j Y Z) (parts : Parts E A Y G U W)
    (ch : Choice z i A U K C) : Pool c z i j A Y K C (i :: (K ++ G)) := by
  have split := ch.split.nodup_iff.mpr st.jump.nd
  obtain ⟨nk, _, dis⟩ := List.nodup_append.mp split
  have up (a : Fin m) (ha : a ∈ K) := (parts.u a).mp (ch.sub ha)
  have sub (a : Fin m) (ha : a ∈ K ++ G) : a ∈ E ∧ a ∉ Y := by
    rcases List.mem_append.mp ha with ak | ag
    · exact ⟨(up a ak).1, (up a ak).2.2⟩
    · obtain ⟨he, _, hy⟩ := (parts.g a).mp ag
      exact ⟨he, hy⟩
  have out : ∀ t, t ∉ E → t ∉ K ++ G := fun t he ht => he (sub t ht).1
  refine ⟨?_, List.mem_cons_self, ?_, ?_, ?_, ?_,
    (fun {a} ha => List.mem_cons_of_mem _ (List.mem_append.mpr (.inl ha))), ch.split, ch.bound⟩
  · apply List.nodup_cons.mpr
    refine ⟨out i st.frame.mi, List.nodup_append.mpr ⟨nk, parts.ng, ?_⟩⟩
    intro a ha b hb eq
    subst b
    exact ((parts.g a).mp hb).2.1 (up a ha).2.1
  · exact fun e => (List.mem_cons.mp e).elim st.frame.ij.symm (out j st.frame.mj)
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | mem
    · exact Nat.le_refl _
    · exact (st.frame.dom t (sub t mem).1).1
  · intro t ty ti inside
    exact (sub t ((List.mem_cons.mp inside).resolve_left ti)).2 ty
  · intro t tc inside
    have ta := ch.split.mem_iff.mp (List.mem_append.mpr (.inr tc))
    rcases List.mem_cons.mp inside with eq | mem
    · exact st.jump.mi (eq ▸ ta)
    rcases List.mem_append.mp mem with tk | tg
    · exact dis t tk t tc rfl
    · exact ((parts.g t).mp tg).2.1 ta

theorem permute_subset_sum {L : List (Fin m)} (nd : W.Nodup) (nl : L.Nodup)
    (sub : W ⊆ L) (h : ∀ a, a ∉ W → x a = z a) (eq : (W.map x).sum = (W.map z).sum)
    (hx : Feasible c R x) (hz : Feasible c R z) :
    (L.map (other c x)).sum = (L.map (other c z)).sum := by
  have XX := sum_on_superset nd nl sub h eq
  have := mass_other_sum (x := x) (c := c) (U := L) (fun a _ => hx.1 a)
  have := mass_other_sum (x := z) (c := c) (U := L) (fun a _ => hz.1 a)
  omega

namespace Solo

variable (sh : Solo c z w R h k d u v E i j A s Y Z G U W)
include sh

theorem small (a) (ha : a ∈ W) : z a ≤ s := by
  obtain ⟨ae,aa,_⟩ := (sh.parts.w a).mp ha
  exact sh.st.jump.small a (fun e => sh.st.frame.mi (e ▸ ae)) aa

theorem room (a) (ha : a ∈ W) : z i + 1 ≤ c a :=
  Nat.le_trans sh.st.jump.room (sh.st.frame.dom a ((sh.parts.w a).mp ha).1).1

theorem sized : d ≤ G.length + W.length ∧ d ≤ G.length + U.length + 1 := by
  have := sh.parts.cover sh.st.frame.nd
  have := sh.parts.swap.cover sh.st.frame.nd
  have := sh.st.count
  have := sh.st.jump.len
  have := sh.pre.len
  omega

theorem no_i (ne : G ≠ []) : i ∉ Y := by
  intro iy
  obtain ⟨a,ag⟩ := List.exists_mem_of_ne_nil G ne
  obtain ⟨ae,aa,ay⟩ := (sh.parts.g a).mp ag
  exact (List.mem_append.mp (sh.pre.forced iy ae)).elim aa ay

theorem avoidW (ch : Choice z i A U K C) (a) (ha : a ∈ W) : a ∉ i :: (K ++ G) := by
  obtain ⟨ae,_,ay⟩ := (sh.parts.w a).mp ha
  exact (make_pool sh.st sh.pre sh.parts ch).avoid a ay (fun e => sh.st.frame.mi (e ▸ ae))

theorem outsideW : i ∉ W ∧ j ∉ W ∧ ∀ a ∈ A, a ∉ W :=
  ⟨fun e => sh.st.frame.mi ((sh.parts.w i).mp e).1,
   fun e => sh.st.frame.mj ((sh.parts.w j).mp e).1,
   fun a ha e => ((sh.parts.w a).mp e).2.1 ha⟩

/-- Values on W can be assigned after its query order is known.
Only their total and upper bound matter for the remaining argument. -/
theorem redistribute (eq : (W.map x).sum = (W.map z).sum)
    (bound : ∀ a ∈ W, x a ≤ s) (off : ∀ a, a ∉ W → x a = z a) :
    ∃ y, Solo c x y R h k d u v E i j A s Y Z G U W := by
  obtain ⟨iw,jw,aw⟩ := sh.outsideW
  have hx : Feasible c R x := by
    refine ⟨?_,(total_eq_of_partial_sum sh.parts.nw off eq).trans sh.st.hz.2⟩
    intro a
    by_cases ha : a ∈ W
    · have := sh.room a ha
      have := sh.st.jump.low
      have := bound a ha
      omega
    rw [off a ha]
    exact sh.st.hz.1 a
  have xi := off i iw
  have xj := off j jw
  have fixed : A.map x = A.map z := List.map_congr_left (fun a ha => off a (aw a ha))
  have jump : Cross c x h u i j A s := by
    have old := sh.st.jump
    refine ⟨old.nd,old.len,old.mi,old.mj,by rw [xj]; exact old.pos,by rw [xi]; exact old.room,
      by rw [xi,fixed]; exact old.cap,?_,by rw [xi]; exact old.low,?_,?_⟩
    · rw [List.map_cons,xi,fixed]
      exact old.att
    · intro a ha
      rw [off a (aw a ha)]
      exact old.high a ha
    intro a ai aa
    by_cases ha : a ∈ W
    · exact bound a ha
    rw [off a ha]
    exact old.small a ai aa
  obtain ⟨y,hy,tr⟩ := Batch.move_unit hx sh.tr.distinct jump.pos jump.room
  have same : ∀ a, a ∉ W → y a = w a := by
    intro a ha
    by_cases ai : a = i
    · subst a
      rw [tr.gain,sh.tr.gain,xi]
    by_cases aj : a = j
    · subst a
      have := tr.loss
      have := sh.tr.loss
      omega
    rw [← tr.off a aj ai,off a ha,sh.tr.off a aj ai]
  have eq' : (W.map y).sum = (W.map w).sum := by
    have co {a} (ha : a ∈ W) : a ≠ j ∧ a ≠ i :=
      ⟨fun e => jw (e ▸ ha), fun e => iw (e ▸ ha)⟩
    have left : W.map y = W.map x := List.map_congr_left fun a ha =>
      (tr.off a (co ha).1 (co ha).2).symm
    have right : W.map w = W.map z := List.map_congr_left fun a ha =>
      (sh.tr.off a (co ha).1 (co ha).2).symm
    rw [left,right,eq]
  have wy : W ⊆ Y := fun {a} ha => ((sh.parts.w a).mp ha).2.2
  have wz : W ⊆ Z := fun {a} ha => sh.pre.keep a (wy ha) (fun e => iw (e ▸ ha))
  have pr := sh.pre
  refine ⟨y,⟨sh.st.ok,hx,sh.st.frame,jump⟩,hy,tr,?_,sh.parts⟩
  refine ⟨pr.nd,pr.len,?_,pr.nd',pr.len',?_,pr.keep,pr.subset,pr.forced⟩
  · rw [permute_subset_sum sh.parts.nw pr.nd wy off eq hx sh.st.hz]
    exact pr.pass
  rw [permute_subset_sum sh.parts.nw pr.nd' wz same eq' hy sh.hw]
  exact pr.pass'

end Solo

end Transfers.Dimension
