import DimShift

/-!
# A small donor decreases the second peak

The same witness remains maximizing after the transfer. The separating
level is either the minimum capacity on Y or one less.
-/

namespace Transfers.Dimension

variable {m : Nat} {c z x y : Row m} {R h k d : Nat} {u v : Int}
  {O Y J Q : List (Fin m)} {i j a b : Fin m}

variable {w t e : Fin m} {V : List (Fin m)}


structure Lowest (c : Row m) (Y : List (Fin m)) (w : Fin m) : Prop where
  mem : w ∈ Y
  low : ∀ a ∈ Y, c w ≤ c a

theorem lowest (c : Row m) (ne : 0 < Y.length) : ∃ w, Lowest c Y w := by
  induction Y with
  | nil => simp at ne
  | cons a Y ih =>
    by_cases nil : Y = []
    · exact ⟨a,List.mem_cons_self,by simp [nil]⟩
    obtain ⟨w,mn⟩ := ih (List.length_pos_iff.mpr nil)
    by_cases le : c a ≤ c w
    · refine ⟨a,List.mem_cons_self,?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with eq | h
      · rw [eq]
        exact Nat.le_refl _
      exact Nat.le_trans le (mn.low b h)
    refine ⟨w,List.mem_cons_of_mem _ mn.mem,?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with eq | h
    · rw [eq]
      omega
    exact mn.low b h

namespace Support

variable (p : Support c z R h k d u v O Y J i j)
  (r : Shift c z x R h k u v O Y J j b w)
include p r


theorem exact_sum :
    (↑((b :: Y.erase w).map (other c x)).sum : Int) = v + 1 := by
  have same : (Y.erase w).map (other c x) = (Y.erase w).map c := by
    apply List.map_congr_left
    intro a ha
    obtain ⟨aw,ay⟩ := p.ynd.mem_erase_iff.mp ha
    simp [other,r.empty a ay aw]
  have old := p.tight
  rw [cut_sum r.wy c] at old
  rw [List.map_cons,List.sum_cons,same,other]
  have := r.balance
  have := r.live.feasible.1 b
  omega

theorem before (mn : Lowest c Y e) (gap : c w < x w + c e)
    (outside : a ∉ b :: Y.erase w) : other c x a < c e := by
  rw [List.mem_cons,not_or] at outside
  rw [other]
  have := p.atLeast mn.mem
  rcases p.members a with ao | ay | aj
  · have := p.positive a ao
    have := r.retain a ao outside.1
    by_cases big : c e < c a
    · have := p.margin mn.mem ao big
      omega
    omega
  · have aw : a = w :=
      Decidable.byContradiction fun ne => outside.2 ((List.mem_erase_of_ne ne).mpr ay)
    rw [aw]
    omega
  rw [p.ones a aj]
  omega

theorem weak {s : Nat} (mn : Lowest c Y e) (gap : c w < x w + c e)
    (out : a ∉ b :: Y.erase w) (pos : 0 < x a) (target : t ∈ Y.erase w)
    (lo : c e ≤ s + 1) (hi : s ≤ c e) (cut : s < c w)
    (small : c a ≤ s) (large : s < c t) :
    Change c R (voteN c h k u v) x a t := by
  let T := b :: Y.erase w
  have nt : T.Nodup := List.nodup_cons.mpr
    ⟨fun h => p.oy r.bo (List.mem_of_mem_erase h),p.ynd.erase w⟩
  have len : T.length = k := (List.perm_cons_erase r.wy).length_eq.symm.trans p.ys
  have inT : t ∈ T := List.mem_cons_of_mem _ target
  have ne : a ≠ t := fun h => out (h ▸ inT)
  have zero := r.empty t (List.mem_of_mem_erase target) (p.ynd.mem_erase_iff.mp target).1
  obtain ⟨y,hy,tr⟩ := Batch.move_unit r.live.feasible ne pos (by omega)
  refine ⟨y,hy,?_,tr⟩
  intro eq
  have pass := (voteN_true.mp (eq.symm.trans r.live.yes)).2
  have back := Batch.comp_transfer tr r.live.feasible hy
  have sum := transfer_sum back nt
  rw [ite_eq_left inT,ite_eq_right out] at sum
  apply below_top (x := other c y) (s := s) nt len _ _ _ pass
  · have old : (↑(T.map (other c x)).sum : Int) = v + 1 := p.exact_sum r
    omega
  · intro z hz
    by_cases e' : z = t
    · rw [e',other,tr.gain,zero]
      omega
    rw [← back.off z e' (fun eq => out (eq ▸ hz))]
    rcases List.mem_cons.mp hz with zb | zy
    · rw [zb,other]
      have := r.balance
      omega
    obtain ⟨zw,zy'⟩ := p.ynd.mem_erase_iff.mp zy
    rw [other,r.empty z zy' zw,Nat.sub_zero]
    exact Nat.le_trans hi (mn.low z zy')
  intro z hz
  by_cases za : z = a
  · rw [za,other]
    omega
  rw [← back.off z (fun e => hz (e ▸ inT)) za]
  have := p.before r mn gap hz
  omega

theorem send (mn : Lowest c Y e) (gap : c w < x w + c e)
    (out : a ∉ b :: Y.erase w) (pos : 0 < x a) (target : t ∈ Y.erase w)
    (kind : 2 ≤ x a ∨ c a < c e ∨ (c a ≤ c e ∧ c e < c w ∧ c e < c t)) :
    Change c R (voteN c h k u v) x a t := by
  rcases kind with two | lt | ⟨small,cut,large⟩
  · exact p.strong r.live two
      (r.empty t (List.mem_of_mem_erase target) (p.ynd.mem_erase_iff.mp target).1)
  · have := mn.low w r.wy
    have := mn.low t (List.mem_of_mem_erase target)
    exact p.weak r (s := c e - 1) mn gap out pos target
      (by omega) (by omega) (by omega) (by omega) (by omega)
  exact p.weak r mn gap out pos target (Nat.le_succ _) (Nat.le_refl _) cut small large

end Support

#print axioms Support.send

end Transfers.Dimension
