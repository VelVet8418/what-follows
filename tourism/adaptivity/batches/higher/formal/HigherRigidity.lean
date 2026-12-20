import HigherWitness

/-!
# A single residual unit and a support test
-/

namespace Transfers.Higher

open Transfers.Dimension

variable {m : Nat}

structure Critical (c z : Row m) (R h k d : Nat) (u v : Int)
    (O Y : List (Fin m)) (w : Fin m) : Prop extends Floor c R h k d 1 u v O Y where
  rank : h = d+1
  first : u+1 = (R : Int)
  second : v+2 = (↑(Y.map c).sum : Int)
  wy : w ∈ Y
  smallest : ∀ a ∈ Y, c w ≤ c a
  three : 3 ≤ c w
  unit : ∀ a, a ∉ O → a ∉ Y → c a = 1
  gap : ∀ a ∈ O, c a-z a + 2 ≤ c w
  limits : ∀ a ∈ O, 1 ≤ z a ∧ z a ≤ c a
  sum : (O.map z).sum + 1 = R
  enough : d+2 ≤ R

variable {c z : Row m} {R h k d s : Nat} {u v : Int}
  {O Y : List (Fin m)} {b w : Fin m}

namespace Fiber

variable (p : Fiber c z R h k d s u v O Y b)
include p

theorem saturated (wy : w ∈ Y) (mn : ∀ a ∈ Y, c w ≤ c a) :
    h = d+1 ∧ left R z O = s := by
  obtain ⟨j,jo,jy⟩ := p.tail
  have jw : j ≠ w := fun eq => jy (eq.symm ▸ wy)
  obtain ⟨x,_,hx,_,_,same,val,off,_,_⟩ := p.concentrated wy
  obtain ⟨y,hy,tr,no⟩ := p.lose hx same jo (by rw [off j jo jw]; exact p.pos _)
  have right : AboveN (other c y) k v := by
    have load := only_sum (x := x) p.yd wy (fun a ha => off a (p.offO ha))
    have delta := transfer_sum tr p.yd
    rw [ite_eq_right (p.sep b p.last),ite_eq_right jy] at delta
    have := (p.witness wy mn).1
    have := mass_other_sum (U := Y) (x := y) (c := c) (fun a _ => hy.1 a)
    exact ⟨Y,p.yd,p.yl,by omega⟩
  have fail : ¬ AboveN y h u := fun left => no ⟨left,right⟩
  have nw := List.nodup_cons.mpr ⟨p.offO wy,p.nd⟩
  have bw := List.mem_cons_of_mem w p.last
  have miss : j ∉ w :: O := fun e => (List.mem_cons.mp e).elim jw jo
  have eq : ((w :: O).map x).sum = left R z O + (O.map z).sum := by
    rw [List.map_cons,List.sum_cons,val,← List.map_congr_left same]
  have big := p.mass.2
  have cap := p.sum
  have short := p.short
  have rank : h = d+1 := by
    apply Decidable.byContradiction
    intro ne
    apply fail
    have nd := List.nodup_cons.mpr ⟨miss,nw⟩
    apply above_short nd (by rw [List.length_cons,List.length_cons,p.ol]; omega) p.rank_size
    have sum := transfer_sum tr nd
    rw [ite_eq_left List.mem_cons_self,ite_eq_left (List.mem_cons_of_mem j bw)] at sum
    rw [List.map_cons,List.sum_cons,eq] at sum
    omega
  have mul : (h-d)*s = s := by rw [show h-d=1 by omega,Nat.one_mul]
  refine ⟨rank,Nat.le_antisymm ?_ p.positive⟩
  apply Nat.le_of_not_gt
  intro extra
  apply fail
  have sum := transfer_sum tr nw
  rw [ite_eq_right miss,ite_eq_left bw,eq] at sum
  exact ⟨_,nw,by rw [List.length_cons,p.ol,rank],by omega⟩

theorem split_unit (wy : w ∈ Y) (rank : h=d+1) (mass : left R z O = s) : s = 1 := by
  have pos := p.level
  apply Decidable.byContradiction
  intro ne
  have := p.lower
  have := p.ranks
  obtain ⟨a,ay,aw⟩ := untouched (Q := [w]) p.yd (by rw [p.yl]; simp; omega)
  have aw : a ≠ w := fun e => aw (by simp [e])
  obtain ⟨x,_,hx,_,_,same,val,off,_,_⟩ := p.concentrated wy
  have ao := p.offO ay
  have xa := off a ao aw
  obtain ⟨y,hy,tr⟩ := Batch.move_unit hx aw.symm (by omega) (by rw [xa]; exact p.pos a)
  have same' : Agree O z y := fun i hi => (same i hi).trans
    (tr.off i (fun e => p.offO wy (e ▸ hi)) (fun e => ao (e ▸ hi)))
  have yw := tr.loss
  have ya := tr.gain
  have yn : ¬ AboveN y h u := by
    apply below_top (s := s-1) (List.nodup_cons.mpr ⟨p.offO wy,p.nd⟩)
      (by rw [List.length_cons,p.ol,rank])
    · rw [List.map_cons,List.sum_cons,← List.map_congr_left same']
      have cap := p.sum
      rw [show h-d=1 by omega,Nat.one_mul] at cap
      omega
    · intro i hi
      rcases List.mem_cons.mp hi with e | io
      · rw [e]; omega
      rw [← same' i io]
      have := p.raised i io
      omega
    intro i hi
    simp only [List.mem_cons,not_or] at hi
    by_cases ia : i = a
    · rw [ia]; omega
    rw [← tr.off i hi.1 ia,off i hi.2 hi.1]
    exact Nat.zero_le _
  exact yn (p.pass y hy same').1

theorem unit_tail (rank : h=d+1) (mass : left R z O = 1)
    (second : v+2=(↑(Y.map c).sum : Int)) (j) (jo : j ∉ O) (jy : j ∉ Y) : c j = 1 := by
  have pos := p.pos j
  apply Decidable.byContradiction
  intro ne
  have count := p.mass.1
  rw [mass] at count
  obtain ⟨x,hx,same,val,off⟩ := put_one p.nd (fun i _ => p.hz.1 i) jo pos count
  obtain ⟨y,hy,tr,no⟩ := p.lose hx same jo (by omega)
  apply no
  constructor
  · apply keep_two tr (List.nodup_cons.mpr ⟨jo,p.nd⟩) (by rw [List.length_cons,p.ol,rank])
      (List.mem_cons_of_mem j p.last) List.mem_cons_self
    rw [List.map_cons,List.sum_cons,val,← List.map_congr_left same]
    have := p.sum
    have := p.mass.2
    omega
  have clean (a) (ay : a ∈ Y) : other c y a = c a := by
    have aj : a ≠ j := fun e => jy (e ▸ ay)
    have ab : a ≠ b := fun e => p.offO ay (e.symm ▸ p.last)
    unfold other
    rw [← tr.off a ab aj,off a (p.offO ay) aj,Nat.sub_zero]
  exact ⟨Y,p.yd,p.yl,by rw [List.map_congr_left clean]; omega⟩

theorem critical : ∃ w, Critical c z R h k d u v O Y w := by
  obtain ⟨a,ay,mn⟩ := p.minimum
  obtain ⟨rank,mass⟩ := p.saturated ay mn
  have eq := p.split_unit ay rank mass
  have one := mass.trans eq
  clear mass
  subst s
  obtain ⟨sec,gap,_⟩ := p.witness ay mn
  have size := p.capacity ay
  have sum := p.mass.1
  rw [one] at sum
  have second : v+2 = (↑(Y.map c).sum : Int) := by omega
  have cap := p.sum
  rw [show h-d=1 by omega,Nat.one_mul] at cap
  refine ⟨a,p.toFloor,rank,by omega,second,ay,mn,by omega,
    p.unit_tail rank one second,?_,fun a ha => ⟨p.raised a ha,p.hz.1 a⟩,sum,?_⟩
  · intro e eo
    have := gap e eo
    omega
  have le := min_sum (s := 1) (x := z) (O := O.erase b)
    (fun i hi => p.raised i (List.mem_of_mem_erase hi))
  rw [List.length_erase_of_mem p.last,p.ol,Nat.mul_one] at le
  rw [cut_sum p.last z] at sum
  have := p.high
  have := p.lower
  omega

end Fiber

#print axioms Fiber.critical

end Transfers.Higher
