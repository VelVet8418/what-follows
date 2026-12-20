import HigherPair

/-!
# Every capacity in O lies at least two below the minimum on Y

If a column in O has too large a capacity for a direct exchange, move
just enough of its load to w. The new second witness meets its threshold
exactly. One of d+1 possible donors then remains unasked.
-/

namespace Transfers.Higher

open Transfers.Dimension Transfers.One

variable {m : Nat} {c z x : Row m} {R h k d ν : Nat} {u v : Int}
  {O Y T Q : List (Fin m)} {w a j e : Fin m}

private theorem weak_drop (hx : Feasible c R x) (pos : 0 < x a) (room : x e < c e)
    (nt : T.Nodup) (len : T.length = k)
    (tight : (↑(T.map (other c x)).sum : Int) = v+1)
    (inside : ∀ i ∈ T, ν ≤ other c x i)
    (outside : ∀ i, i ∉ T → other c x i < ν)
    (miss : a ∉ T) (hit : e ∈ T) (large : ν < other c x e)
    (yes : voteN c h k u v x = true) (aq : a ∉ Q) (eq : e ∉ Q) :
    OpenAt c R (voteN c h k u v) (fun _ => x) Q := by
  obtain ⟨y,hy,tr⟩ := Batch.move_unit hx (show a ≠ e from fun h => miss (h.symm ▸ hit)) pos room
  have rev := Batch.comp_transfer tr hx hy
  have sum := transfer_sum rev nt
  rw [ite_eq_right miss,ite_eq_left hit] at sum
  have no : ¬ AboveN (other c y) k v := by
    apply below_top (s := ν) nt len (by omega)
    · intro i hi
      by_cases ie : i = e
      · subst i
        have := rev.loss
        omega
      rw [← rev.off i ie (fun h => miss (h ▸ hi))]
      exact inside i hi
    intro i hi
    have old := outside i hi
    by_cases ia : i = a
    · subst i
      rw [rev.gain]
      exact old
    rw [← rev.off i (fun h => hi (h.symm ▸ hit)) ia]
    exact Nat.le_of_lt old
  exact ⟨x,y,hx,hy,fun h => no (voteN_true.mp (h.symm.trans yes)).2,
    fun _ _ _ _ => rfl,Batch.transfer_agree tr aq eq⟩

namespace Critical

variable (p : Critical c z R h k d u v O Y w)
include p

private theorem oversized (hx : Feasible c R x) (cut : Cut x h 1 (u+1) (w :: O))
    (xw : 2 ≤ x w) (nt : T.Nodup) (len : T.length = k)
    (tight : (↑(T.map (other c x)).sum : Int) = v+1)
    (inside : ∀ i ∈ T, c w-1 ≤ other c x i)
    (outside : ∀ i, i ∉ T → other c x i < c w-1)
    (only : ∀ i ∈ w :: O, i ∈ T → 2 ≤ x i)
    (high : ∀ i ∈ Y.erase w, i ∈ T ∧ c w ≤ other c x i) : False := by
  have yes : voteN c h k u v x = true :=
    voteN_true.mpr ⟨cut.passes,T,nt,len,by omega⟩
  have off := Compact.exhausted (x := x) cut.nd
    (by have := hx.2; have := p.first; have := cut.cap; omega)
  have fresh (i) (hi : i ∉ w :: O) : x i < 1 ∧ x i < c i :=
    ⟨by rw [off i hi]; decide,by rw [off i hi]; exact p.pos i⟩
  apply obstruction p.ok (fun _ => x)
  intro Q _ bound
  have sy := List.length_erase_of_mem p.wy
  rw [p.yl] at sy
  have sw := p.yd.erase w
  have := p.ranks
  have := p.rank
  by_cases full : Y.erase w ⊆ Q
  · have unseen (i) (miss : i ∉ Y.erase w) : i ∉ Q := by
      intro iq
      have large := (List.nodup_cons.mpr ⟨miss,sw⟩).length_le_of_subset
        (show i :: Y.erase w ⊆ Q from fun {_} e =>
          (List.mem_cons.mp e).elim (fun h => h ▸ iq) (fun h => full h))
      rw [List.length_cons] at large
      omega
    obtain ⟨j,jo,jy⟩ := p.tail
    have jw : j ∉ w :: O := fun e => (List.mem_cons.mp e).elim
      (fun h => jy (h.symm ▸ p.wy)) jo
    exact drop_at_cut hx cut yes (fun _ _ _ _ => rfl)
      ⟨w,List.mem_cons_self,unseen w p.yd.not_mem_erase,xw⟩
      ⟨j,jw,unseen j (fun e => jy (List.mem_of_mem_erase e)),fresh j jw⟩
  obtain ⟨e,ey,eq⟩ := missing full
  obtain ⟨ew,ey'⟩ := p.yd.mem_erase_iff.mp ey
  have empty : e ∉ w :: O := fun h => (List.mem_cons.mp h).elim ew (fun o => p.sep _ o ey')
  obtain ⟨a,ao,aq⟩ := untouched (Q := Q) cut.nd (by rw [cut.len]; omega)
  by_cases two : 2 ≤ x a
  · exact drop_at_cut hx cut yes (fun _ _ _ _ => rfl) ⟨a,ao,aq,two⟩
      ⟨e,empty,eq,fresh e empty⟩
  exact weak_drop hx (cut.high a ao) (fresh e empty).2 nt len tight inside outside
    (fun ha => two (only _ ao ha)) (high e ey).1
    (by have := (high e ey).2; have := p.three; omega) yes aq eq

theorem separated (a) (ao : a ∈ O) : c a+2 ≤ c w := by
  apply Nat.le_of_not_gt
  intro near
  have big := p.shifted ao (by omega)
  have za := (p.limits a ao).2
  have gap := p.gap a ao
  have three := p.three
  let β := c a-c w+1
  let Δ := z a-β
  have fit : 2 ≤ β ∧ β ≤ c a ∧ 2 ≤ Δ+1 ∧ Δ+1 ≤ c w ∧ c a-β = c w-1 := by
    unfold Δ β
    omega
  have aw : a ≠ w := fun h => p.wo (h ▸ ao)
  let r := answerAt z a β
  have ra : r a = β := by simp [r,answerAt]
  have rest (i) (ne : i ≠ a) : r i = z i := by simp [r,answerAt,ne]
  have cap (i) (io : i ∈ O) : r i ≤ c i := by
    by_cases ia : i = a
    · subst i; rw [ra]; omega
    rw [rest i ia]
    exact (p.limits _ io).2
  have sum : (O.map r).sum + (Δ+1) = R := by
    have eq := p.sum
    rw [cut_sum ao z] at eq
    rw [cut_sum ao r,ra,List.map_congr_left
      (fun i hi => rest i (p.nd.mem_erase_iff.mp hi).1)]
    unfold Δ β at *
    omega
  obtain ⟨x,hx,same,xw,off⟩ := put_one p.nd cap p.wo fit.2.2.2.1 sum
  have xa := (same a ao).symm.trans ra
  have old (i) (io : i ∈ O) (ia : i ≠ a) : x i = z i :=
    (same i io).symm.trans (rest _ ia)
  have clean (i) (iy : i ∈ Y.erase w) : other c x i = c i := by
    obtain ⟨iw,mem⟩ := p.yd.mem_erase_iff.mp iy
    unfold other
    rw [off i (fun o => p.sep i o mem) iw,Nat.sub_zero]
  have atA : other c x a = c w-1 := by unfold other; omega
  have cut : Cut x h 1 (u+1) (w :: O) := by
    apply p.support_cut hx (List.nodup_cons.mpr ⟨p.wo,p.nd⟩)
      (by rw [List.length_cons,p.ol,p.rank])
    · intro i hi
      rcases List.mem_cons.mp hi with e | io
      · rw [e]; omega
      by_cases ia : i = a
      · rw [ia]; omega
      rw [old i io ia]
      exact (p.limits _ io).1
    intro i hi
    simp only [List.mem_cons,not_or] at hi
    exact off _ hi.2 hi.1
  have nt : (a :: Y.erase w).Nodup := List.nodup_cons.mpr
    ⟨fun e => p.sep a ao (List.mem_of_mem_erase e),p.yd.erase w⟩
  apply p.oversized hx cut (by omega) nt ((List.perm_cons_erase p.wy).length_eq.symm.trans p.yl)
  · rw [List.map_cons,List.sum_cons,atA,List.map_congr_left clean]
    have eq := p.second
    rw [cut_sum p.wy c] at eq
    omega
  · intro i hi
    rcases List.mem_cons.mp hi with h | h
    · rw [h,atA]; exact Nat.le_refl _
    rw [clean _ h]
    have := p.smallest i (List.mem_of_mem_erase h)
    omega
  · intro i hi
    simp only [List.mem_cons,not_or] at hi
    by_cases iw : i = w
    · subst i; unfold other; omega
    by_cases io : i ∈ O
    · have := p.gap i io
      unfold other
      rw [old i io hi.1]
      omega
    have iy : i ∉ Y := fun h => hi.2 ((List.mem_erase_of_ne iw).mpr h)
    have := p.unit i io iy
    unfold other
    omega
  · intro i io hit
    rcases List.mem_cons.mp io with eq | o
    · rw [eq]; omega
    have e := (List.mem_cons.mp hit).resolve_right
      (fun h => p.sep i o (List.mem_of_mem_erase h))
    rw [e]
    omega
  intro i iy
  exact ⟨List.mem_cons_of_mem _ iy,by rw [clean i iy]; exact p.smallest _ (List.mem_of_mem_erase iy)⟩

end Critical

#print axioms Critical.separated

end Transfers.Higher
