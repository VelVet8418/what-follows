import HigherFill

/-!
# The residual mass cannot fill a witness column to within one unit
-/

namespace Transfers.Higher

open Transfers.Dimension

variable {m : Nat} {c z x y : Row m} {R h k d s n : Nat} {u v : Int}
  {O Y T : List (Fin m)} {b w : Fin m}

theorem bounded_part (nd : T.Nodup) (n s : Nat) (bound : n ≤ T.length*s) :
    ∃ l : Row m, total l = n ∧ (T.map l).sum = n ∧
      (∀ a ∈ T, l a ≤ s) ∧ (∀ a, a ∉ T → l a = 0) := by
  obtain ⟨l,sum,limits,off⟩ := allocate_bounded nd (fun _ => 0) (fun _ => 0) (fun _ => s) n
    (fun _ _ => Nat.zero_le _) (by simp [List.map_const',List.sum_replicate_nat])
    (by simpa only [List.map_const',List.sum_replicate_nat] using bound)
  exact ⟨l,(Compact.supported nd off).trans sum,sum,fun a ha => (limits a ha).2,off⟩

theorem keep_two (tr : Transfer b w x y) (nd : T.Nodup) (len : T.length = h)
    (bt : b ∈ T) (wt : w ∈ T) (gt : u < (↑(T.map x).sum : Int)) :
    AboveN y h u := by
  have eq := transfer_sum tr nd
  rw [ite_eq_left bt,ite_eq_left wt] at eq
  exact ⟨_,nd,len,by omega⟩

namespace Fiber

variable (p : Fiber c z R h k d s u v O Y b)
include p

private theorem extra_positions (wy : w ∈ Y) :
    ∃ V : List (Fin m), V.Nodup ∧ V.length+1 = h-d ∧
      ∀ a ∈ V, a ∈ Y ∧ a ∉ w :: O := by
  let V := (Y.erase w).take (h-d-1)
  have sub := List.take_sublist (h-d-1) (Y.erase w)
  refine ⟨V,sub.nodup (p.yd.erase w),?_,?_⟩
  · unfold V
    rw [List.length_take,List.length_erase_of_mem wy,p.yl]
    have := p.ranks
    have := p.short
    omega
  intro a av
  obtain ⟨aw,ay⟩ := p.yd.mem_erase_iff.mp (sub.subset av)
  exact ⟨ay,fun e => (List.mem_cons.mp e).elim aw (p.offO ay)⟩

/-- Prescribe n at w in the passing class. Fill a small block first,
then fill all remaining positions subject to those lower bounds. -/
theorem pack (wy : w ∈ Y) (start : s ≤ n) (room : n ≤ c w)
    (small : n ≤ left R z O) :
    ∃ x, ∃ T : List (Fin m), Feasible c R x ∧ Agree O z x ∧ x w = n ∧
      T.Nodup ∧ T.length = h ∧ b ∈ T ∧ w ∈ T ∧ u < (↑(T.map x).sum : Int) := by
  obtain ⟨V,nv,len,places⟩ := p.extra_positions wy
  have mul : (h-d)*s = V.length*s+s := by rw [← len,Nat.succ_mul]
  let need := (h-d)*s-n
  obtain ⟨l,tot,part,low,off⟩ := bounded_part nv need s (by unfold need; omega)
  let S := w :: O
  let B := free (List.finRange m) S
  have ns : S.Nodup := List.nodup_cons.mpr ⟨p.offO wy,p.nd⟩
  have nb : B.Nodup := free_nd (List.nodup_finRange m)
  have vb : V ⊆ B := fun {a} ha =>
    mem_free.mpr ⟨List.mem_finRange a,(places a ha).2⟩
  have bounds (a) (_ : a ∈ B) : l a ≤ c a := by
    by_cases av : a ∈ V
    · exact Nat.le_trans (low a av) (Nat.le_of_lt (p.at_least (places a av).1))
    rw [off a av]
    exact Nat.zero_le _
  have lower : (B.map l).sum ≤ left R z O-n := by
    have := Compact.list_le_total nb l
    have := p.mass.2
    unfold need at tot
    omega
  have upper : left R z O-n ≤ (B.map c).sum := by
    have eq : total z = z w + (O.map z).sum + (B.map z).sum := by
      rw [on_full ns z]
      rfl
    have := mass_sum_le (x := z) (y := c) (U := B) (fun a _ => p.hz.1 a)
    have := p.mass.1
    have := p.small w wy
    have := p.hz.2
    omega
  obtain ⟨x,sx,rng,away⟩ := allocate_bounded nb (answerAt z w n) l c
    (left R z O-n) bounds lower upper
  have fixed (a) (ha : a ∈ S) := away a (fun e => (mem_free.mp e).2 ha)
  have xw : x w = n := by rw [fixed w List.mem_cons_self]; simp [answerAt]
  have same : Agree O z x := by
    intro a ao
    have aw : a ≠ w := fun e => p.offO wy (e ▸ ao)
    rw [fixed a (List.mem_cons_of_mem _ ao)]
    simp [answerAt,aw]
  have xs : (S.map x).sum = n + (O.map z).sum := by
    rw [List.map_congr_left fixed]
    exact union_sum (p.offO wy) _ _
  have hx : Feasible c R x := by
    constructor
    · intro a
      by_cases inside : a ∈ S
      · rcases List.mem_cons.mp inside with e | ao
        · rw [e,xw]
          exact room
        rw [← same a ao]
        exact p.hz.1 a
      exact (rng a (mem_free.mpr ⟨List.mem_finRange a,inside⟩)).2
    rw [on_full ns x,xs]
    have := p.mass.1
    change n + (O.map z).sum + (B.map x).sum = R
    omega
  have nd := no_repeat ns nv (fun a ha e => (places a e).2 ha)
  have lenS : S.length = d+1 := congrArg Nat.succ p.ol
  refine ⟨x,S ++ V,hx,same,xw,nd,?_,?_,?_,?_⟩
  · rw [List.length_append,lenS]
    omega
  · exact List.mem_append.mpr (.inl (List.mem_cons_of_mem _ p.last))
  · exact List.mem_append.mpr (.inl List.mem_cons_self)
  rw [List.map_append,List.sum_append,xs]
  have := mass_sum_le (x := l) (y := x) (U := V) (fun a ha => (rng a (vb ha)).1)
  have := p.sum
  unfold need at part
  omega

theorem capacity (wy : w ∈ Y) : left R z O + 2 ≤ c w := by
  apply Nat.le_of_not_gt
  intro narrow
  have := p.at_least wy
  obtain ⟨x,T,hx,same,xw,nt,len,bt,wt,gt⟩ :=
    p.pack (n := c w-1) wy (by omega) (by omega) (by omega)
  obtain ⟨y,hy,tr,fail⟩ := p.lose hx same (p.offO wy) (by omega)
  apply fail
  refine ⟨keep_two tr nt len bt wt gt,?_⟩
  have alt := Batch.comp_transfer tr hx hy
  apply exchange_above alt (p.pass x hx same).2
  have := alt.gain
  have one : other c x w = 1 := by unfold other; omega
  omega

end Fiber

#print axioms Fiber.capacity

end Transfers.Higher
