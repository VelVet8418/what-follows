import CompactCompare

/-!
# The only possible replacement

If the occupied middle column carries at least two units, a qualifying
second-row witness must omit exactly that column. Its replacement is
a single large column holding the entire first-row deficit.
-/

namespace Transfers.Compact.Family

variable {m a p H : Nat} {c x y z : Row m} {A W L Q : List (Fin m)}
  {B i j k w : Fin m}

variable (f : Family c a p H A W B L)
include f

theorem concentration (hx : Feasible c (totalX a H) x)
    (hw : w ∈ W) (full : x w = residual c x A) (large : 2 ≤ residual c x A)
    (pass : AboveN (other c x) p (capY c W)) :
    c w = residual c x A ∧ ∃ i ∈ A, other c x i + 1 = residual c x A := by
  obtain ⟨Y,yd,yl,big⟩ := pass
  obtain ⟨U,Z,ud,zd,size,away,sub,exchange⟩ := differences f.wd yd (yl.trans f.lw.symm)
  obtain ⟨loss,empty⟩ := f.middle_drop hx hw full
  have limit := f.outside_mass x ud away
  have bal := exchange (other c x)
  unfold capY at big
  have short : (Z.map (other c x)).sum + residual c x A ≤ (U.map (other c x)).sum + 1 := by
    omega
  have nonempty : 0 < U.length := by
    apply Nat.lt_of_not_ge
    intro zero
    have nil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero zero)
    rw [nil, List.map_nil, List.sum_nil] at short
    omega
  have hit : w ∈ Z := by
    apply Decidable.byContradiction
    intro miss
    have := f.full_middle (x := x) sub
      (fun k hk => empty k (sub hk) (fun e => miss (e ▸ hk)))
    omega
  have otherFull (k) (hk : k ∈ Z.erase w) : x k = 0 := by
    obtain ⟨ne,mem⟩ := zd.mem_erase_iff.mp hk
    exact empty k (sub mem) ne
  have low := f.full_middle (Z := Z.erase w)
    (fun {_} hi => sub (List.mem_of_mem_erase hi)) otherFull
  rw [List.length_erase_of_mem hit] at low
  rw [Batch.list_mass (other c x) hit] at short
  have atW : other c x w + residual c x A = c w := by
    rw [← full, other, Nat.sub_add_cancel (hx.1 w)]
  have fit := hx.1 w
  have singleton : U.length = 1 := by omega
  obtain ⟨i, eq⟩ := List.length_eq_one_iff.mp singleton
  have mi := away i (by simp [eq])
  rw [eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at short
  have needed : c w ≤ other c x i + 1 := by omega
  have ia : i ∈ A := by
    have lo := (f.cw _ hw).1
    rcases f.member i with ha | inW | rfl | inL
    · exact ha
    · exact False.elim (mi inW)
    · rw [other, f.cb] at needed
      omega
    · rw [other, f.cl i inL] at needed
      omega
  have all : other c x i + 1 ≤ residual c x A :=
    Nat.add_le_add_right (Batch.cell_le_mass (other c x) ia) 1
  exact ⟨by omega, i, ia, by omega⟩

theorem replacement (hx : Feasible c (totalX a H) x)
    (hw : w ∈ W) (full : x w = residual c x A) (eq : c w = residual c x A)
    (hi : i ∈ A) (deficit : other c x i + 1 = residual c x A) :
    AboveN (other c x) p (capY c W) := by
  have fresh : i ∉ W.erase w := fun h => f.aw hi (List.mem_of_mem_erase h)
  have same (k) (hk : k ∈ W.erase w) : other c x k = c k := by
    obtain ⟨ne,mem⟩ := f.wd.mem_erase_iff.mp hk
    rw [other, (f.middle_drop hx hw full).2 k mem ne, Nat.sub_zero]
  refine ⟨i :: W.erase w, List.nodup_cons.mpr ⟨fresh,f.wd.erase w⟩, ?_, ?_⟩
  · rw [List.length_cons, List.length_erase_of_mem hw, f.lw]
    have := f.two
    have := f.ap
    omega
  · rw [List.map_cons, List.sum_cons, List.map_congr_left same, capY, Batch.list_mass c hw]
    omega

theorem middle_iff (hx : Feasible c (totalX a H) x)
    (hw : w ∈ W) (full : x w = residual c x A) (large : 2 ≤ residual c x A) :
    AboveN (other c x) p (capY c W) ↔
      c w = residual c x A ∧ ∃ i ∈ A, other c x i + 1 = residual c x A := by
  refine ⟨f.concentration hx hw full large, ?_⟩
  rintro ⟨eq,i,hi,d⟩
  exact f.replacement hx hw full eq hi d

theorem middle_intact (hx : Feasible c (totalX a H) x) (low : (W.map x).sum ≤ 1) :
    AboveN (other c x) p (capY c W) := by
  have := mass_other_sum (U := W) (fun k _ => hx.1 k)
  exact ⟨W, f.wd, f.lw, by unfold capY; omega⟩

end Transfers.Compact.Family

#print axioms Transfers.Compact.Family.concentration
#print axioms Transfers.Compact.Family.middle_iff
