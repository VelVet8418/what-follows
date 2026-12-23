import SixEmpty
namespace Transfers.Six
open Batch
variable {m R q h s u : Nat} {c x y : Row m} {r j k l i a b t : Fin m} {V : Int}
variable {p : Nat → Fin m}

def Pass (c : Row m) (R : Nat) (V : Int) (r j : Fin m) (q : Nat) :=
  ∃ x, Feasible c R x ∧ x r = 0 ∧ x j = q ∧ test c R V x = true

theorem Active.pass (act : Active c R V r 0 j q) : Pass c R V r j q := by
  obtain ⟨x,_,hx,_,xr,_,xj,_,yes,_⟩ := act
  exact ⟨x,hx,xr,xj,yes⟩

theorem Empty.spare_out (d : Empty c R V r j p) {W : List (Fin m)}
    (len : W.length = 3) (mem : j ∈ W) (k : Fin m) :
    ∃ i, i ≠ r ∧ i ≠ j ∧ i ≠ k ∧ i ∉ W := by
  obtain ⟨i,_,miss⟩ := untouched (Q := [r,j,k] ++ W.erase j) (List.nodup_finRange m) (by
    have := d.size
    rw [List.length_append,List.length_erase_of_mem mem,List.length_finRange]
    simp; omega)
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or] at miss
  exact ⟨i,miss.1.1,miss.1.2.1,miss.1.2.2,fun hi => miss.2
    ((List.mem_erase_of_ne miss.1.2.1).mpr hi)⟩

theorem Empty.step (d : Empty c R V r j p) (qp : q > 0) (h2 : h ≥ 2)
    (sum : q+h+1=R) (jq : q+1 ≤ c j) (pass : Pass c R V r j q) :
    ∃ y l, l ≠ r ∧ Pack c R j (q+1) (p q) h l 0 y ∧ test c R V y = true := by
  obtain ⟨x,hx,xr,xj,yes⟩ := pass
  have kr := d.run.pr q
  have kj := d.run.pk q
  have ge := d.lower hx xr xj qp (by omega) yes
  have cap := hx.1 (p q)
  have sub := sub3 hx d.run.kr kr kj
  have fit : h ≤ c (p q) := by omega
  obtain ⟨l,lr,lj,lk,bl⟩ := d.large_spare (p q)
  obtain ⟨y,dy⟩ := pack kj lj lk.symm jq fit (Nat.zero_le _) (show q+1+h+0=R by omega)
  refine ⟨y,l,lr,dy,?_⟩
  apply Classical.byContradiction
  intro no
  have split : ∃ w, Feasible c R w ∧ w r=0 ∧ w j=q ∧ w (p q)=h ∧ test c R V w=true := by
    by_cases eq : x (p q) = h
    · exact ⟨x,hx,xr,xj,eq,yes⟩
    have full : x (p q) = h+1 := by omega
    have dx (a : Fin m) (aj : a ≠ j) (ak : a ≠ p q) :
        Pack c R j q (p q) (h+1) a 0 x := by
      have s := sub3 hx kj aj ak
      exact ⟨hx,kj,aj,ak.symm,xj,full,by omega,by omega⟩
    obtain ⟨W,w⟩ := (dx l lj lk).witness yes
    have mem := ((dx l lj lk).cycle.cycle.exchange.down dy.cycle.cycle.exchange
      (by omega) w no).1
    obtain ⟨i,ir,ij,ik,miss⟩ := d.spare_out w.len mem (p q)
    obtain ⟨z,dz⟩ := pack kj ij ik.symm (show q ≤ c j by omega) fit (d.pos i) sum
    refine ⟨z,dz.ok,dz.off kr.symm ir.symm d.run.kr.symm,dz.xr,dz.xj,?_⟩
    exact Classical.byContradiction (fun fail => miss (((dx i ij ik).down dz (by omega) w fail).1))
  obtain ⟨z,hz,zr,zj,zk,zy⟩ := split
  obtain ⟨b,db⟩ := pack kj lj lk.symm (show q ≤ c j by omega) fit (d.pos l) sum
  have byes : test c R V b = true := by
    rw [← d.run.tree z b hz db.ok zr (db.off kr.symm lr.symm d.run.kr.symm)
      (zj.trans db.xr.symm) (by rw [zj,zk,db.xj])]
    exact zy
  obtain ⟨W,w⟩ := db.witness byes
  have miss := (db.cycle.down dy.cycle (by omega) w no).2.1
  obtain ⟨t,dt⟩ := pack kj lj lk.symm (show q ≤ c j by omega) (show h-1 ≤ c (p q) by omega)
    bl (show q+(h-1)+2=R by omega)
  have bad : test c R V t ≠ true := by
    intro good
    have lo := d.lower dt.ok (dt.off kr.symm lr.symm d.run.kr.symm) dt.xr qp (by omega) good
    rw [dt.xj] at lo
    omega
  exact miss (db.down dt (by omega) w bad).1

theorem Empty.descend (d : Empty c R V r j p) (qp : q > 0) (qs : q ≤ s)
    (room : s+3 ≤ R) (fit : s ≤ c j) (pass : Pass c R V r j q) :
    Pass c R V r j s ∧ p q = p s := by
  induction qs with
  | refl => exact ⟨pass,rfl⟩
  | @step t h ih =>
    obtain ⟨prev,eq⟩ := ih (by omega) (by omega)
    obtain ⟨y,l,lr,dy,yes⟩ := d.step (Nat.lt_of_lt_of_le qp h) (show R-t-1 ≥ 2 by omega)
      (by omega) fit prev
    refine ⟨⟨y,dy.ok,dy.off (d.run.pr t).symm lr.symm d.run.kr.symm,dy.xr,yes⟩,eq.trans ?_⟩
    exact (d.pin dy (d.run.pr t) lr (by omega) (by omega) yes (by omega)).symm

#print axioms Empty.descend
