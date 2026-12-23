import TotalFamily

/-!
# A complete description of the passing rows

A successful first pair and second witness are disjoint. Their
combined capacity forces the pair to use one high position. A seven
can be paired only with a two or a one. The six can also use a three.
-/
namespace Transfers.ExactTotal.Family
variable {m : Nat} {f : Family m} {i j l : Fin m} {x : Row m}
  {a b : Nat} {W : List (Fin m)}

theorem at_core (f : Family m) (nd : W.Nodup) (len : W.length = f.k + 1) :
    (W.map f.c).sum ≤ 7 + f.V := by
  have le := top_sum_le (x := f.c) (s := 3) f.nc (fun _ h => (f.center h).1)
    (fun i h => Nat.le_trans (f.small ((f.cover i).resolve_left h)).2 (by decide)) nd
    (by rw [len,f.lenC])
  rwa [f.balance] at le

theorem extra_col (f : Family m) (nd : W.Nodup) (len : W.length = f.k + 2) :
    (W.map f.c).sum ≤ 9 + f.V := by
  obtain ⟨o,ho⟩ := f.o_pos
  have nc := List.nodup_cons.mpr ⟨(fun h => f.ct h (f.ot ho) : o ∉ f.C),f.nc⟩
  have low (i) (hi : i ∈ o :: f.C) : 2 ≤ f.c i := by
    rcases List.mem_cons.mp hi with rfl | h
    · rw [f.co i ho]; omega
    have := f.center h; omega
  have high (i) (hi : i ∉ o :: f.C) : f.c i ≤ 2 :=
    (f.small ((f.cover i).resolve_left fun h => hi (List.mem_cons_of_mem o h))).2
  have le := top_sum_le nc low high nd (by rw [List.length_cons,len,f.lenC])
  rw [List.map_cons,List.sum_cons,f.balance,f.co _ ho] at le
  omega

private theorem disjoint (ok : f.OK x) (ne : i ≠ j) (sum : x i + x j = 8)
    (nw : W.Nodup) (len : W.length = f.k)
    (large : f.V ≤ (W.map (other f.c x)).sum) : i ∉ W := by
  intro hi
  have mass := mass_other_sum (U := W) (fun l _ => ok.1 l)
  have lo := Batch.cell_le_mass x hi
  by_cases hj : j ∈ W
  · have pay := Gap.mass_sub (U := [i,j]) (by simp [ne]) (V := W) (by simp [hi,hj]) x
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,sum] at pay
    obtain ⟨l,_,miss⟩ := untouched (Q := W) f.nc (by rw [f.lenC,len]; omega)
    have le := f.at_core (List.nodup_cons.mpr ⟨miss,nw⟩) (by rw [List.length_cons,len])
    rw [List.map_cons,List.sum_cons] at le
    omega
  have le := f.at_core (List.nodup_cons.mpr ⟨hj,nw⟩) (by rw [List.length_cons,len])
  rw [List.map_cons,List.sum_cons] at le
  have := ok.1 j
  omega

theorem capacity (ok : f.OK x) (yes : f.Yes x) (ne : i ≠ j) (sum : x i + x j = 8) :
    f.c i + f.c j ≤ 9 := by
  obtain ⟨W,nw,len,gt⟩ := (voteN_true.mp yes).2
  have large : f.V ≤ (W.map (other f.c x)).sum := by omega
  have mj := disjoint ok ne.symm (by omega) nw len large
  have mi := disjoint ok ne sum nw len large
  have nd : (i :: j :: W).Nodup := List.nodup_cons.mpr
    ⟨by simp [ne,mi],List.nodup_cons.mpr ⟨mj,nw⟩⟩
  have le := f.extra_col nd (by simp [len])
  simp only [List.map_cons,List.sum_cons] at le
  have := mass_other_sum (U := W) (fun l _ => ok.1 l)
  omega

theorem shape (ok : f.OK x) (yes : f.Yes x) :
    ∃ i j, i ∈ f.H ∧ i ≠ j ∧ x i + x j = 8 ∧ 5 ≤ x i ∧ 0 < x j ∧
      (i = f.b → j ∈ f.M) ∧ (i ∈ f.A → j ∈ f.T) := by
  obtain ⟨p,q,ne,gt⟩ := (above_two_iff _ _).mp (voteN_true.mp yes).1
  have le := pair_le x ne
  have total := ok.2
  obtain ⟨i,j,ij,sum,heavy⟩ : ∃ i j, i ≠ j ∧ x i + x j = 8 ∧ 4 ≤ x i := by
    by_cases h : 4 ≤ x p
    · exact ⟨p,q,ne,by omega,h⟩
    exact ⟨q,p,ne.symm,by omega,by omega⟩
  have ci := ok.1 i
  have cj := ok.1 j
  have hi : i ∈ f.H := by
    rcases f.cover i with h | h
    · rcases f.inC.mp h with a | a
      · exact a
      have := f.cz i a; omega
    have := f.small h; omega
  have cap := capacity ok yes ij sum
  have := f.high hi
  refine ⟨i,j,hi,ij,sum,by omega,by omega,?_,?_⟩
  · intro e
    have ib : f.c i = 6 := e.symm ▸ f.cb
    rcases f.cover j with h | h
    · rcases f.inC.mp h with u | u
      · have := f.high u; omega
      exact f.inM.mpr (.inl u)
    rcases f.inT.mp h with o | l
    · exact f.inM.mpr (.inr o)
    have := f.cl j l; omega
  intro ha
  have := f.ca i ha
  exact (f.cover j).resolve_left (fun h => by have := f.center h; omega)

theorem good_pair (f : Family m) (hi : i ∈ f.H) (hj : j ∈ f.T) (sum : a+b = 8)
    (ei : a ≤ f.c i) (ej : b ≤ f.c j) :
    f.OK (pair i a j b) ∧ f.Yes (pair i a j b) := by
  have ne : i ≠ j := fun e => f.high_tail hi (e.symm ▸ hj)
  have ok : f.OK (pair i a j b) := by
    refine ⟨?_,(pair_sum ne _ _).trans sum⟩
    intro l
    by_cases li : l = i
    · rw [li,left]; exact ei
    by_cases lj : l = j
    · rw [lj,right ne]; exact ej
    rw [off li lj]; omega
  refine ⟨ok,voteN_true.mpr ⟨(above_two_iff _ _).mpr ⟨i,j,ne,?_⟩,?_⟩⟩
  · rw [left,right ne]; omega
  have hc := f.hc hi
  refine ⟨f.C.erase i,f.nc.erase _,by rw [List.length_erase_of_mem hc,f.lenC]; omega,?_⟩
  have same (l) (hl : l ∈ f.C.erase i) : other f.c (pair i a j b) l = f.c l := by
    obtain ⟨li,lc⟩ := f.nc.mem_erase_iff.mp hl
    have lj : l ≠ j := fun e => f.ct (e ▸ lc) hj
    simp [other,off li lj]
  rw [List.map_congr_left same]
  have bal := f.balance
  rw [Batch.list_mass f.c hc] at bal
  have := f.high hi
  omega

theorem main_pair (f : Family m) (hj : j ∈ f.M) :
    f.OK (pair f.b 6 j 2) ∧ f.Yes (pair f.b 6 j 2) := by
  have ne : f.b ≠ j := fun e => f.high_middle f.hb (e.symm ▸ hj)
  rcases f.inM.mp hj with hz | ho
  · have ok : f.OK (pair f.b 6 j 2) := by
      refine ⟨?_,pair_sum ne 6 2⟩
      intro l
      by_cases li : l = f.b
      · rw [li,left,f.cb]; decide
      by_cases lj : l = j
      · rw [lj,right ne,f.cz _ hz]; decide
      rw [off li lj]; omega
    refine ⟨ok,voteN_true.mpr ⟨(above_two_iff _ _).mpr
      ⟨f.b,j,ne,by rw [left,right ne]; decide⟩,?_⟩⟩
    obtain ⟨o,ho⟩ := f.o_pos
    have miss : o ∉ f.C := fun h => f.ct h (f.ot ho)
    have hb := f.hc f.hb
    have jc := f.zc hz
    have h := f.nc.mem_erase_iff.mpr ⟨ne.symm,jc⟩
    let W := (f.C.erase f.b).erase j
    have nd : (o :: W).Nodup := List.nodup_cons.mpr
      ⟨fun e => miss (List.mem_of_mem_erase (List.mem_of_mem_erase e)),(f.nc.erase _).erase _⟩
    refine ⟨o :: W,nd,?_,?_⟩
    · have := f.someA
      unfold W
      rw [List.length_cons,List.length_erase_of_mem h,List.length_erase_of_mem hb,f.lenC]
      unfold k; omega
    have same (l) (hl : l ∈ o :: W) : other f.c (pair f.b 6 j 2) l = f.c l := by
      have both : l ≠ f.b ∧ l ≠ j := by
        rcases List.mem_cons.mp hl with rfl | u
        · exact ⟨fun e => miss (e.symm ▸ hb),fun e => miss (e.symm ▸ jc)⟩
        obtain ⟨lj,p⟩ := (f.nc.erase f.b).mem_erase_iff.mp u
        exact ⟨(f.nc.mem_erase_iff.mp p).1,lj⟩
      simp [other,off both.1 both.2]
    rw [List.map_congr_left same,List.map_cons,List.sum_cons,f.co _ ho]
    have bal := f.balance
    rw [Batch.list_mass f.c hb,Batch.list_mass f.c h,f.cb,f.cz _ hz] at bal
    unfold W
    omega
  exact f.good_pair f.hb (f.ot ho) (by decide) (by rw [f.cb]; decide) (by rw [f.co _ ho]; decide)

#print axioms shape
#print axioms good_pair
#print axioms main_pair

end Transfers.ExactTotal.Family
