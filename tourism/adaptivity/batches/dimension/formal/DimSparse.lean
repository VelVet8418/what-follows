import DimRich
import DimJointCount

/-!
# Sparse joint failure with both endpoints large enough

In this orientation the second row supplies all replies. Its exclusive
part W supplies the high entries. Scheduling the low values on U keeps
one zero available if any position of U is still free.
-/

namespace Transfers.Dimension

variable {m : Nat} {c z : Row m} {R h k d s t : Nat} {u v : Int}
  {E A H G U W : List (Fin m)} {i j : Fin m}

theorem sparse_regular_budget (lim : Budget c R h k d u v)
    (st : Arena c z R h k d u v E i j A s)
    (cy : Cross c (other c z) k v j i H t) (parts : Parts E A H G U W)
    (poor : (U.map (other c z)).sum < d - G.length)
    (fit : t ≤ c i) : False := by
  let y := other c z
  let test := fun a : Fin m => decide (a ∈ W ∧ y a = t)
  let K := H.filter test
  let F := H.filter (fun a => !test a)
  let L := binary (U.map y).sum U.length
  let outer : Rule m := fun A a => if a ∈ U then offer U L A else y a
  let rule := pairRule (j :: i :: (K ++ G)) (K.map y ++ G.map y) j i
    (y j+1) (y i-1) false outer
  have split : (K ++ F).Perm H := List.filter_append_perm test H
  have iu : i ∉ U := fun h => st.frame.mi ((parts.u i).mp h).1
  have ju : j ∉ U := fun h => st.frame.mj ((parts.u j).mp h).1
  have clear (a) (ha : a ∈ U) : a ∉ j :: i :: (K ++ G) ∧ a ∉ F := by
    obtain ⟨_,aa,ah⟩ := (parts.u a).mp ha
    have ai : a ≠ i := fun e => iu (e ▸ ha)
    have aj : a ≠ j := fun e => ju (e ▸ ha)
    have ag : a ∉ G := fun h => ((parts.g a).mp h).2.1 aa
    simp [aj,ai,K,F,ah,ag]
  obtain ⟨su,sw⟩ := joint_count st cy parts
  apply obstruction (lim.flip st.hz).tree.1 rule
  intro Q nq bound
  obtain ⟨x,s',sx,cx,off,_,answers,hidden⟩ :=
    distribute_sparse st cy parts (by omega) nq
  have rev := flip_budget lim sx cx
  have back : Cross c (other c (other c x)) h u i j A s' := by
    rw [other_other sx.hz]
    exact sx.jump
  have same (a) (ha : a ∉ U) : other c x a = y a := congrArg (c a - ·) (off a ha)
  have sameK : K.map (other c x) = K.map y := by
    apply List.map_congr_left
    exact fun a ha => same a (fun hu => (clear a hu).1 (by simp [ha]))
  have sameG : G.map (other c x) = G.map y := by
    apply List.map_congr_left
    exact fun a ha => same a (fun hu => (clear a hu).1 (by simp [ha]))
  unfold rule
  rw [← sameK, ← sameG, ← same j ju, ← same i iu]
  apply sparse_open (F := F) (d := d) rev.hz cx back rev.frame.ij parts.ng parts.nw
    (free_places rev parts.swap) _ split _ _ fit (by simp) (by simpa using sw)
    nq bound outer
  · intro D a C eq _
    by_cases ha : a ∈ U
    · simp only [outer,ite_eq_left ha]
      exact answers.reply eq ha
    simp [outer,ha,same a ha]
  · intro B eqB nb paid
    subst B
    have miss := spare nb parts.nu (fun a ha => (clear a ha).1)
      (by simp only [List.length_cons,List.length_append]; omega) bound paid
    obtain ⟨a,ha,aq,zero⟩ := hidden miss
    exact ⟨a,(clear a ha).2,(clear a ha).1,aq,by rw [zero]; exact rev.positive,
      by rw [zero]; exact lim.pos a⟩
  · intro a ha
    obtain ⟨ae,aa,ah⟩ := (parts.w a).mp ha
    obtain ⟨ci,cj⟩ := st.frame.dom a ae
    exact ⟨ah,aa,Nat.le_trans cx.room cj,ci⟩
  · intro a ha
    have cond : a ∈ W ∧ y a = t := of_decide_eq_true (List.mem_filter.mp ha).2
    have au : a ∉ U := fun hu => (clear a hu).1 (by simp [ha])
    exact ⟨cond.1,(same a au).trans cond.2⟩
  · intro a ha eq
    obtain ⟨_,aa,ah⟩ := (parts.w a).mp ha
    have au : a ∉ U := fun hu => aa ((parts.u a).mp hu).2.1
    have eq' := (same a au).symm.trans eq
    simp [K,test,ha,ah,eq']

theorem sparse_regular (lim : Limit c R h k d u v)
    (st : Arena c z R h k d u v E i j A s)
    (cy : Cross c (other c z) k v j i H t) (parts : Parts E A H G U W)
    (poor : (U.map (other c z)).sum < d - G.length)
    (fit : t ≤ c i) : False :=
  sparse_regular_budget lim.budget st cy parts poor fit

end Transfers.Dimension
