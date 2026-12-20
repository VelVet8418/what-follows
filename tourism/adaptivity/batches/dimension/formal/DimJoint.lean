import DimRotate

/-!
# Closing the simultaneous-failure case
-/

namespace Transfers.Dimension

variable {m : Nat} {c z : Row m} {R h k d s t : Nat} {u v : Int}
  {E A H G U W : List (Fin m)} {i j : Fin m}

private theorem tiny_sparse (lim : Budget c R h k d u v)
    (st : Arena c z R h k d u v E i j A s)
    (cy : Cross c (other c z) k v j i H t) (parts : Parts E A H G U W)
    (tiny : c i < t) (low : ∀ a ∈ U, other c z a ≤ 1) : False := by
  by_cases empty : G = []
  · subst G
    exact no_spare_budget lim st cy parts tiny low
  obtain ⟨g,hg⟩ := List.exists_mem_of_ne_nil G empty
  obtain ⟨ge,ga,gh⟩ := (parts.g g).mp hg
  have gj : g ≠ j := fun e => st.frame.mj (e ▸ ge)
  obtain ⟨x,hx,first,second,value,positive,fixed⟩ := move_three st cy tiny ge ga gh
  have first' : Cross c (other c (other c x)) h u j g A s := by
    rw [other_other hx]
    exact first
  obtain ⟨su,sw⟩ := joint_count st cy parts
  have len := List.length_erase_of_mem hg
  have fit : t ≤ c j := Nat.le_trans cy.low (Nat.sub_le ..)
  have room : other c x g + 1 ≤ c j := by
    rw [value]
    exact cy.room
  let y := other c x
  let test := fun a : Fin m => decide (a ∈ W ∧ y a = t)
  let K := H.filter test
  let F := H.filter (fun a => !test a)
  have split : (K ++ F).Perm H := List.filter_append_perm test H
  let B := g :: j :: (K ++ G.erase g)
  let rule := pairRule B (K.map y ++ (G.erase g).map y) g j
    (y g + 1) (y j - 1) true (fun _ a => y a)
  apply obstruction (lim.flip st.hz).tree.1 rule
  intro Q nq bound
  apply sparse_open (F := F) (d := d) (other_feasible hx) second first' gj
    (parts.ng.erase g) parts.nw _ _ split _ _ fit
    (fun _ => ⟨room,(st.frame.dom g ge).2⟩) (by simp; omega) nq bound
    (fun _ a => y a) (fun _ _ _ _ _ => rfl)
  · intro B' eq nb paid
    subst B'
    have nu : (i :: U).Nodup := List.nodup_cons.mpr
      ⟨fun e => st.frame.mi ((parts.u i).mp e).1,parts.nu⟩
    have clear (a) (ha : a ∈ i :: U) : a ∉ F ∧ a ∉ B := by
      have info : a ≠ j ∧ a ∉ H ∧ a ∉ G := by
        rcases List.mem_cons.mp ha with e | e
        · subst a
          exact ⟨st.frame.ij,cy.mj,fun h => st.frame.mi ((parts.g i).mp h).1⟩
        obtain ⟨ae,aa,ah⟩ := (parts.u a).mp e
        exact ⟨fun h => st.frame.mj (h ▸ ae),ah,fun h => ((parts.g a).mp h).2.1 aa⟩
      have ag : a ≠ g := fun e => info.2.2 (e ▸ hg)
      have miss : a ∉ G.erase g := fun e => info.2.2 (List.mem_of_mem_erase e)
      simp [B,K,F,info.1,info.2.1,ag,miss]
    have left := spare nb nu (fun a ha => (clear a ha).2)
      (by simp only [List.length_cons,List.length_append]; omega) bound paid
    obtain ⟨a,ha,aq⟩ : ∃ a ∈ i :: U, a ∉ Q := by
      apply Classical.byContradiction
      intro no
      exact left (fun {a} ha => Decidable.byContradiction fun h => no ⟨a,ha,h⟩)
    refine ⟨a,(clear a ha).1,(clear a ha).2,aq,?_⟩
    rcases List.mem_cons.mp ha with eq | au
    · subst a
      unfold other
      have := hx.1 i
      omega
    obtain ⟨ae,aa,_⟩ := (parts.u a).mp au
    have le := low a au
    have eq : other c x a = other c z a := congrArg (c a - ·) (fixed a aa)
    have := threshold_three st tiny
    have := (st.frame.dom a ae).2
    omega
  · intro a ha
    obtain ⟨ag,aG⟩ := parts.ng.mem_erase_iff.mp ha
    obtain ⟨ae,aa,ah⟩ := (parts.g a).mp aG
    have high := (st.frame.dom a ae).2
    exact ⟨ag,fun e => st.frame.mj (e ▸ ae),ah,aa,Nat.le_trans room high,high⟩
  · intro a ha
    obtain ⟨ae,aa,ah⟩ := (parts.w a).mp ha
    have high := (st.frame.dom a ae).2
    exact ⟨ah,aa,Nat.le_trans room high,high⟩
  · intro a ha
    exact of_decide_eq_true (List.mem_filter.mp ha).2
  · intro a ha eq
    exact List.mem_filter.mpr ⟨((parts.w a).mp ha).2.2,decide_eq_true ⟨ha,eq⟩⟩

private theorem poor_side (lim : Budget c R h k d u v)
    (st : Arena c z R h k d u v E i j A s)
    (cy : Cross c (other c z) k v j i H t) (parts : Parts E A H G U W)
    (poor : (U.map (other c z)).sum < d - G.length) : False := by
  by_cases fit : t ≤ c i
  · exact sparse_regular_budget lim st cy parts poor fit
  obtain ⟨su,_⟩ := joint_count st cy parts
  obtain ⟨x,s',sx,cx,_,low,_,_⟩ :=
    distribute_sparse (Q := []) st cy parts (by omega) (by simp)
  exact tiny_sparse lim sx cx parts (by omega) low

theorem simultaneous_budget (lim : Budget c R h k d u v)
    (st : Arena c z R h k d u v E i j A s)
    (cy : Cross c (other c z) k v j i H t) : False := by
  obtain ⟨G,U,W,parts⟩ := parts_exists st.frame.nd A H
  by_cases left : (U.map (other c z)).sum < d - G.length
  · exact poor_side lim st cy parts left
  by_cases right : (W.map z).sum < d - G.length
  · have back : Cross c (other c (other c z)) h u i j A s := by
      rw [other_other st.hz]
      exact st.jump
    exact poor_side (lim.flip st.hz) (flip_budget lim st cy) back parts.swap
      (by rw [other_other st.hz]; exact right)
  exact both_rich_budget lim st cy parts (by omega) (by omega)

theorem simultaneous (lim : Limit c R h k d u v)
    (st : Arena c z R h k d u v E i j A s)
    (cy : Cross c (other c z) k v j i H t) : False :=
  simultaneous_budget lim.budget st cy

#print axioms simultaneous

end Transfers.Dimension
