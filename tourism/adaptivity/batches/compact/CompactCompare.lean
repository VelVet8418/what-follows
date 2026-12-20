import CompactFirst

/-!
# Comparing a second-row witness with the middle block

A witness with j columns outside W omits exactly j columns of W.
Its outside contribution is at most the total deficit on A, one per
outside column, and one extra unit for B.
-/

namespace Transfers.Compact

variable {m a p H : Nat} {c x y z : Row m} {A W L Q : List (Fin m)}
  {B i j k w : Fin m}

variable {Y U Z : List (Fin m)}

theorem differences (wd : W.Nodup) (yd : Y.Nodup) (len : Y.length = W.length) :
    ∃ U Z : List (Fin m), U.Nodup ∧ Z.Nodup ∧ U.length = Z.length ∧
      (∀ i ∈ U, i ∉ W) ∧ Z ⊆ W ∧
      ∀ y : Row m, (W.map y).sum + (U.map y).sum = (Y.map y).sum + (Z.map y).sum := by
  obtain ⟨U,ud,um,_,_⟩ := avoid_columns yd W
  obtain ⟨Z,zd,zm,_,_⟩ := avoid_columns wd Y
  have wu : (W ++ U).Nodup := List.nodup_append.mpr ⟨wd,ud,
    fun i hi j hj e => ((um j).mp hj).2 (e ▸ hi)⟩
  have yz : (Y ++ Z).Nodup := List.nodup_append.mpr ⟨yd,zd,
    fun i hi j hj e => ((zm j).mp hj).2 (e ▸ hi)⟩
  have perm : (W ++ U).Perm (Y ++ Z) := by
    rw [List.perm_ext_iff_of_nodup wu yz]
    intro i
    by_cases hw : i ∈ W <;> by_cases hy : i ∈ Y <;> simp [um, zm, hw, hy]
  have eq := perm.length_eq
  rw [List.length_append, List.length_append, len] at eq
  refine ⟨U,Z,ud,zd,by omega,fun i hi => ((um i).mp hi).2,
    fun {_} hi => ((zm _).mp hi).1, ?_⟩
  intro y
  simpa only [List.map_append, List.sum_append] using (perm.map y).sum_nat

private theorem sum_fee (le : ∀ i ∈ U, y i ≤ x i + 1) :
    (U.map y).sum ≤ (U.map x).sum + U.length := by
  induction U with
  | nil => simp
  | cons i U ih =>
    have := le i List.mem_cons_self
    have := ih (fun k hk => le k (List.mem_cons_of_mem _ hk))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

namespace Family

variable (f : Family c a p H A W B L)
include f

/-- The one exceptional non-unit column outside A and W is B. -/
theorem outside_mass (x : Row m) (ud : U.Nodup) (away : ∀ i ∈ U, i ∉ W) :
    (U.map (other c x)).sum ≤ residual c x A + U.length := by
  let d : Row m := fun k => if k = B then 1 else if k ∈ A then other c x k else 0
  have db : d B = 1 := by simp [d]
  have da (k) (hk : k ∈ A) : d k = other c x k := by simp [d, hk, f.ab hk]
  have total : total d = residual c x A := by
    have off (k) (hk : k ∉ B :: A) : d k = 0 := by
      simp at hk
      simp [d,hk]
    have mb : B ∉ A := fun hb => f.ab hb rfl
    rw [supported (List.nodup_cons.mpr ⟨mb, f.ad⟩) off, List.map_cons,
      List.sum_cons, db, List.map_congr_left da, residual, Nat.add_comm]
  have fee (k) (hk : k ∈ U) : other c x k ≤ d k + 1 := by
    rcases f.member k with ha | hw | rfl | hl
    · rw [da k ha]
      omega
    · exact False.elim (away k hk hw)
    · rw [db, other, f.cb]
      omega
    · rw [other, f.cl k hl]
      omega
  have sum := sum_fee fee
  have upper := list_le_total ud d
  rw [total] at upper
  omega

theorem full_middle (sub : Z ⊆ W) (empty : ∀ i ∈ Z, x i = 0) :
    4 * Z.length ≤ (Z.map (other c x)).sum := by
  have lower (k) (hk : k ∈ Z) : 4 ≤ other c x k := by
    rw [other, empty k hk, Nat.sub_zero]
    exact (f.cw _ (sub hk)).1
  simpa only [List.map_const', List.sum_replicate_nat, Nat.mul_comm Z.length 4] using
    mass_sum_le (U := Z) (x := fun _ => 4) (y := other c x) lower

theorem middle_drop (hx : Feasible c (totalX a H) x)
    (hw : w ∈ W) (full : x w = residual c x A) :
    (W.map (other c x)).sum + residual c x A = (W.map c).sum ∧
      ∀ k ∈ W, k ≠ w → x k = 0 := by
  have mw : w ∉ A := fun ha => f.aw ha hw
  have off := (f.occupies hx mw full).2
  have fixed (k) (hk : k ∈ W) (kw : k ≠ w) : x k = 0 :=
    off k (fun ha => f.aw ha hk) kw
  have rest (k) (hk : k ∈ W.erase w) : x k = 0 := by
    obtain ⟨ne,mem⟩ := f.wd.mem_erase_iff.mp hk
    exact fixed k mem ne
  have eq := mass_other_sum (U := W) (fun k _ => hx.1 k)
  rw [Batch.list_mass x hw, sum_zero rest, full] at eq
  exact ⟨by omega, fixed⟩

end Family

#print axioms differences
#print axioms Family.outside_mass
#print axioms Family.middle_drop

end Transfers.Compact
