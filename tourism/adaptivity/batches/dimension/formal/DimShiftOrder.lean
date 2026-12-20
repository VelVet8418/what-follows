import DimShiftLoss

/-!
# Serving the large entry last among equal capacities
-/

namespace Transfers.Dimension

variable {m : Nat} {c z x y : Row m} {R h k d : Nat} {u v : Int}
  {O Y J Q : List (Fin m)} {i j a b : Fin m}

variable {w t e : Fin m} {V : List (Fin m)}


def lastRule (V : List (Fin m)) (x : Row m) (w : Fin m) : Rule m :=
  fun A a => if a ∈ V then offer V ((V.erase w).map x ++ [x w]) A else x a

theorem reserve_entry (x : Row m) (nv : V.Nodup) (wv : w ∈ V) (nq : Q.Nodup) :
    ∃ y a, Rearranged V x y ∧ Follows (lastRule V x w) Q y ∧
      a ∈ V ∧ y a = x w ∧ (a ∈ Q → V ⊆ Q) := by
  have len : V.length = ((V.erase w).map x).length + 1 := by
    simpa using (List.perm_cons_erase wv).length_eq
  obtain ⟨a,T,y,pm,sup,vals,ya,last,off⟩ := supply_last x nv nq len (x w)
  refine ⟨y,a,⟨?_,off⟩,?_,pm.subset List.mem_cons_self,ya,last⟩
  · apply (pm.symm.map y).trans
    rw [List.map_cons,ya,vals,← List.map_cons]
    exact (List.perm_cons_erase wv).symm.map x
  intro A b C eq
  by_cases bv : b ∈ V
  · simpa [lastRule,bv] using sup.reply eq bv
  simp [lastRule,bv,off b bv]

def ties (c x : Row m) (O : List (Fin m)) (b w : Fin m) :=
  w :: (O.erase b).filter (fun a => decide (c a = c w ∧ x a = 1))

namespace Support

variable (p : Support c z R h k d u v O Y J i j)
  (r : Shift c z x R h k u v O Y J j b w)
include p r


omit r in
theorem outside (ay : a ∈ Y) (aw : a ≠ w) : a ∉ ties c x O b w := by
  intro h
  have rest := (List.mem_cons.mp h).resolve_left aw
  exact p.oy (List.mem_of_mem_erase (List.mem_filter.mp rest).1) ay

theorem tied : (ties c x O b w).Nodup := by
  refine List.nodup_cons.mpr ⟨?_,List.filter_sublist.nodup (p.ond.erase b)⟩
  intro h
  exact p.oy (List.mem_of_mem_erase (List.mem_filter.mp h).1) r.wy

theorem rotate (re : Rearranged (ties c x O b w) x y) :
    Shift c z y R h k u v O Y J j b w := by
  let V := ties c x O b w
  have info (a) (ha : a ∈ V) :
      a = w ∨ (a ≠ b ∧ a ∈ O) ∧ c a = c w ∧ x a = 1 := by
    rcases List.mem_cons.mp ha with e | h
    · exact .inl e
    obtain ⟨hb,rest⟩ := List.mem_filter.mp h
    exact .inr ⟨p.ond.mem_erase_iff.mp hb,of_decide_eq_true rest⟩
  have same (a) (ha : a ∈ V) : c a = c w :=
    (info a ha).elim (fun e => by rw [e]) (fun h => h.2.1)
  have pos (a) (ha : a ∈ V) : 0 < x a := by
    rcases info a ha with e | h
    · rw [e]
      exact r.wypos
    rw [h.2.2]
    omega
  have new (a) (ha : a ∈ V) : 0 < y a := by
    obtain ⟨t,ht,e⟩ := List.mem_map.mp (re.vals.subset (List.mem_map_of_mem (f := y) ha))
    rw [← e]
    exact pos t ht
  have num : Match.positives y = Match.positives x := by
    apply List.filter_congr
    intro a _
    by_cases av : a ∈ V
    · simp [pos a av,new a av]
    rw [re.off a av]
  have xb : y b = x b := by
    apply re.off
    intro h
    rcases info b h with e | rest
    · exact p.oy r.bo (e ▸ r.wy)
    exact rest.1.1 rfl
  have back (a) (ha : a ∈ J) : y a = x a := by
    apply re.off
    intro h
    rcases info a h with e | rest
    · exact p.yj r.wy (e ▸ ha)
    exact p.oj rest.1.2 ha
  obtain ⟨hy,eq⟩ := constant_stable (h := h) (k := k) (u := u) (v := v)
    (p.tied r) same r.live.feasible y re
  refine ⟨⟨hy,by rw [num]; exact r.live.num,eq.trans r.live.yes⟩,
    r.bo,r.wy,by rw [xb]; exact r.balance,?_,new w List.mem_cons_self,?_,?_,?_⟩
  · intro a ao ab
    have le := r.retain a ao ab
    by_cases av : a ∈ V
    · have value := ((info a av).resolve_left (fun e => p.oy ao (e ▸ r.wy))).2.2
      have := new a av
      omega
    rw [re.off a av]
    exact le
  · intro a ay aw
    rw [re.off a (p.outside ay aw)]
    exact r.empty a ay aw
  · intro a aj ne
    rw [back a aj]
    exact r.tail a aj ne
  rw [xb,back j p.jj]
  exact r.hole

end Support

end Transfers.Dimension
