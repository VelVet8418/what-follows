import TriOriginException

/-!
# Deciding the branch from the recipient value

Above the crossing, the residual budget guarantees both tests. Below
it, a second-row witness on W would force the first row to fail.
-/

namespace Transfers.Triple.Origin

variable {m R d t q k : Nat} {c z x y w r α : Row m} {u v : Int}
  {E L A B C D W M Y U V G F Q P X : List (Fin m)} {p i j a b g h : Fin m} {S : List Nat}

variable (o : Origin c R d u v E p L z j A C D B W α t)
include o

theorem fixed (hb : b ∈ W) (same : Agree (E.erase b) x z) : Agree C x z := by
  intro i hi
  have ib : i ≠ b := fun eq => o.cw i hi (eq.symm ▸ hb)
  exact same i (o.setup.nd.mem_erase_iff.mpr ⟨ib,o.ce hi⟩)

theorem low_failure (hb : b ∈ W) (hx : Feasible c R x) (same : Agree (E.erase b) x z)
    (low : x p ≤ z p) (test : v < (↑(W.map (other c x)).sum : Int)) : ¬ AboveN x 3 u := by
  have fixed := o.fixed hb same
  have small (i) (ip : i ≠ p) (ic : i ∉ C) : x i ≤ t := by
    rcases o.setup.full i with he | he | hl
    · by_cases hw : i ∈ W
      · exact Nat.le_trans (Batch.cell_le_mass x hw) (Nat.le_trans (witness_mass hx test) o.k_le)
      have ib : i ≠ b := fun eq => hw (eq.symm ▸ hb)
      rw [same i (o.setup.nd.mem_erase_iff.mpr ⟨ib,he⟩)]
      exact o.outside he ic hw
    · exact False.elim (ip he)
    · exact Nat.le_trans (hx.1 i) (o.laws.tail_bound o.norm i hl)
  let y : Row m := fun i => if i = p then z p else if i ∈ C then z i else t
  have le (i) : x i ≤ y i := by
    by_cases ip : i = p
    · simpa [y,ip] using low
    by_cases ic : i ∈ C
    · simp [y,ip,ic,fixed i ic]
    simpa [y,ip,ic] using small i ip ic
  have yp : y p = z p := by simp [y]
  have ya (i) (hi : i ∈ A) : y i = z i := by
    have ip : i ≠ p := fun eq => o.jump.mi (eq ▸ hi)
    by_cases ic : i ∈ C
    · simp [y,ip,ic]
    have hit := (List.mem_append.mp (o.split.mem_iff.mpr hi)).resolve_left ic
    simp [y,ip,ic,o.zd hit]
  have no : ¬ AboveN y 3 u := by
    apply below_top (s := t) (List.nodup_cons.mpr ⟨o.jump.mi,o.jump.nd⟩) o.jump.len
    · rw [List.map_cons,List.sum_cons,yp,List.map_congr_left ya]
      exact Int.le_of_eq o.jump.cap
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hit
      · rw [yp]; exact o.jump.low
      · rw [ya i hit]; exact o.jump.high i hit
    · intro i miss
      rw [List.mem_cons,not_or] at miss
      have ic : i ∉ C := fun hit => miss.2 (o.ca hit)
      simp [y,miss.1,ic]
  rintro ⟨Y,nd,len,big⟩
  have := mass_sum_le (U := Y) (x := x) (y := y) (fun i _ => le i)
  exact no ⟨Y,nd,len,by omega⟩

theorem complete_peak (none : D.length = 0) (fixed : Agree C x z)
    (ic : i ∉ C) (high : z p < x i) : AboveN x 3 u := by
  have := o.length
  refine ⟨i :: C, List.nodup_cons.mpr ⟨ic,o.cd⟩, by rw [List.length_cons]; omega, ?_⟩
  rw [List.map_cons,List.sum_cons,List.map_congr_left fixed]
  have cap := o.cap
  rw [none,Nat.zero_mul] at cap
  omega

private theorem unit_peak (single : D.length = 1) (one : t = 1) (zero : J R u = 0)
    (hx : Feasible c R x) (fixed : Agree C x z) (high : z p < x p) : AboveN x 3 u := by
  let P := p :: C
  have nd : P.Nodup := List.nodup_cons.mpr ⟨o.pc,o.cd⟩
  have len : P.length = 2 := by have := o.length; rw [List.length_cons]; omega
  let U := rest (List.finRange m) P
  have mass : R = (P.map x).sum + (U.map x).sum := by
    rw [← hx.2,total]
    exact block_sum (List.nodup_finRange _) nd (fun {_} _ => List.mem_finRange _) _
  have total := o.total_eq
  have cap := o.cap
  rw [single,one,zero] at total
  rw [single,one] at cap
  have px : (P.map x).sum = x p + (C.map z).sum := by
    rw [List.map_cons,List.sum_cons,List.map_congr_left fixed]
  by_cases done : u < (↑(P.map x).sum : Int)
  · obtain ⟨i, hw⟩ := List.exists_mem_of_ne_nil W
      (List.length_pos_iff.mp (by rw [o.norm.lw]; decide))
    have miss : i ∉ P := fun h => (List.mem_cons.mp h).elim (o.norm.wp o.setup hw) (o.wc hw)
    exact ⟨i :: P,List.nodup_cons.mpr ⟨miss,nd⟩,by rw [List.length_cons,len],
      by rw [List.map_cons,List.sum_cons]; omega⟩
  obtain ⟨i, hi, pos⟩ : ∃ i ∈ U, 0 < x i := by
    apply Classical.byContradiction
    intro no
    have empty := zero_sum (U := U) (x := x) (fun i hi =>
      Nat.eq_zero_of_not_pos (fun h => no ⟨i,hi,h⟩))
    omega
  exact ⟨i :: P,List.nodup_cons.mpr ⟨(mem_rest.mp hi).2,nd⟩,by rw [List.length_cons,len],
    by rw [List.map_cons,List.sum_cons]; omega⟩

theorem high_success (hx : Feasible c R x) (fixed : Agree C x z) (high : z p < x p) :
    PassN c 3 3 u v x := by
  have top : AboveN x 3 u := by
    by_cases none : D.length = 0
    · exact o.complete_peak none fixed o.pc high
    obtain ⟨single,one,zero,_⟩ := o.exception (by omega)
    exact o.unit_peak single one zero hx fixed high
  refine ⟨top, W, o.norm.wd, o.norm.lw, (witness_iff hx o.norm.v_lt).mpr ?_⟩
  have clean := append_nd (List.nodup_cons.mpr ⟨o.pc,o.cd⟩) o.norm.wd
    (fun i hi => (List.mem_cons.mp hi).elim (fun e => e.symm ▸ o.pw) (o.cw i))
  have le := Batch.subtotal_le clean x
  rw [List.map_append,List.sum_append,List.map_cons,List.sum_cons,
    List.map_congr_left fixed,hx.2] at le
  have total := o.total_eq
  have := o.jk
  by_cases none : D.length = 0
  · rw [none,Nat.zero_mul] at total
    omega
  obtain ⟨single,one,zero,unit⟩ := o.exception (by omega)
  rw [single,one] at total
  omega

#print axioms low_failure
#print axioms high_success

end Transfers.Triple.Origin
