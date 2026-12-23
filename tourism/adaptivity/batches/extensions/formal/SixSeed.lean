import SixActive
namespace Transfers.Six
open Batch
variable {m R v q s h : Nat} {c x y : Row m} {r j k l i a b t : Fin m} {V : Int}
variable {p : Nat → Fin m} {next : Nat → Tree m}

theorem Top.choose (top : Top c r j a) (ij : i ≠ j) (ik : i ≠ k) (lj : l ≠ j)
    (lk : l ≠ k) (il : i ≠ l) (v : Nat) :
    ∃ t, j ≠ t ∧ a ≠ t ∧ k ≠ t ∧
      base c r v i + base c r v l ≤ c a + base c r v t := by
  by_cases ia : i = a
  · subst i
    exact ⟨l,lj.symm,il,lk.symm,by rw [base_off _ _ top.ar]; omega⟩
  by_cases la : l = a
  · subst l
    exact ⟨i,ij.symm,il.symm,ik.symm,by rw [base_off _ _ top.ar]; omega⟩
  by_cases ir : i = r
  · subst i
    have := top.ge l il.symm lj
    exact ⟨r,ij.symm,top.ar,ik.symm,by rw [base_off _ _ il.symm]; omega⟩
  have := top.ge i ir ij
  exact ⟨l,lj.symm,Ne.symm la,lk.symm,by rw [base_off _ _ ir]; omega⟩

theorem Pack.avoids {W : List (Fin m)} (d : Pack c R r v j q k h x)
    (w : Wit (other c x) V W) (mj : j ∉ W) (mk : k ∉ W) : Quiet c V r v j k := by
  refine ⟨W,w.mono ?_,mj,mk⟩
  intro i hi
  rw [d.idle (fun e => mj (e ▸ hi)) (fun e => mk (e ▸ hi))]
  exact Nat.le_refl _

theorem Lift.seed (d : Lift c R V r v j p) (top : Top c r j a)
    (pq : p q ≠ a) (act : Active c R V r v j q) (qp : q > 0)
    (dx : Pack c R r v j q (p q) h x) (yes : test c R V x = true)
    (h2 : h ≥ 2) (nq : ¬Quiet c V r v j (p q)) :
    ∃ t, Seed c R V r v j a (p q) t q h := by
  have vr : v ≤ c r := by rw [← dx.xr]; exact dx.ok.1 _
  have qj : q ≤ c j := by rw [← dx.xj]; exact dx.ok.1 _
  have hk : h ≤ c (p q) := by rw [← dx.xk]; exact dx.ok.1 _
  obtain ⟨y,dy⟩ := pack d.run.kr top.ar top.aj.symm vr qj
    (Nat.le_trans hk (top.ge _ dx.kr dx.jk.symm)) dx.sum
  obtain ⟨W,nd,len,high⟩ := dx.yes_iff.mp yes
  have w : Wit (other c x) V W := ⟨nd,len,high⟩
  have mk := dx.exclude dy pq (d.only top pq act qp dy pq) w
  have mem : j ∈ W := Classical.byContradiction (fun mj => nq (dx.avoids w mj mk))
  obtain ⟨i,l,ji,jl,il,hi,hl,sum⟩ := w.split mem
  have ik : i ≠ p q := fun e => mk (e ▸ hi)
  have lk : l ≠ p q := fun e => mk (e ▸ hl)
  obtain ⟨t,jt,at',kt,le⟩ := top.choose ji.symm ik jl.symm lk il v
  rw [dx.yj,dx.idle ji.symm ik,dx.idle jl.symm lk] at sum
  exact ⟨t,top.ar,d.run.kr,dx.kr,top.aj.symm,dx.jk,pq.symm,jt,at',kt,vr,qj,hk,h2,dx.sum,by omega⟩

theorem Lift.earlier (d : Lift c R V r v j p) (top : Top c r j a)
    (pq : p q ≠ a) (act : Active c R V r v j q) (qp : q > 0)
    (ps : p s ≠ a) (act' : Active c R V r v j s) (qs : q < s) (diff : p q ≠ p s) :
    ∃ h t, Seed c R V r v j a (p q) t q h := by
  obtain ⟨x,h,_,dx,yes⟩ := d.candidate top pq act qp
  obtain ⟨y,u,up,dy,_⟩ := d.candidate top ps act' (by omega)
  have := dx.sum
  have := dy.sum
  have nq : ¬Quiet c V r v j (p q) :=
    fun quiet => diff (d.quiet_equal top ps act' (by omega) dx quiet (by omega)).symm
  exact ⟨h,d.seed top pq act qp dx yes (by omega) nq⟩

theorem Lift.two (d : Lift c R V r v j p) (top : Top c r j a)
    (bad : ¬GoodBranch c R (test c R V) r v) (no : NoZero c R V r v j) :
    ∃ k h t q, k ≠ a ∧ Seed c R V r v j a k t q h := by
  have qp : ∀ q, Active c R V r v j q → q > 0 := by
    rintro q ⟨x,_,hx,_,xr,_,xj,_,yes,_⟩
    exact Nat.pos_of_ne_zero (fun e => no x hx xr (xj.trans e) yes)
  obtain ⟨q,hq,qa,_⟩ := outside_pair d.run bad a a
  obtain ⟨s,hs,sa,sq⟩ := outside_pair d.run bad a (p q)
  by_cases lt : q < s
  · obtain ⟨h,t,seed⟩ := d.earlier top qa hq (qp q hq) sa hs lt sq.symm
    exact ⟨_,_,_,_,qa,seed⟩
  have ne : s ≠ q := fun e => sq (congrArg p e)
  obtain ⟨h,t,seed⟩ := d.earlier top sa hs (qp s hs) qa hq (by omega) sq
  exact ⟨_,_,_,_,sa,seed⟩

theorem Lift.no_zero_batch (d : Lift c R V r v j p)
    (bad : ¬GoodBranch c R (test c R V) r v) (no : NoZero c R V r v j)
    (sol : (Tree.ask r next).Solves c R (test c R V)) (depth : (Tree.ask r next).Within c R 3) :
    TwoBatchAtMost c R (test c R V) 4 := by
  obtain ⟨a,top⟩ := get_top c d.size r j
  obtain ⟨k,h,t,q,ka,seed⟩ := d.two top bad no
  obtain ⟨b,br,bj,ba,second⟩ := top.runner d.size
  have hb := Nat.le_trans seed.hk (second k seed.kr seed.jk.symm ka)
  have big := seed.root_high no ba.symm bj.symm br hb (top.ge b br bj) d.pos d.size sol depth
  apply large_batch (vote_tight c R 3 V) d.pos d.size (j := j) _ sol depth
  intro i l ir ij lr lj il
  by_cases ia : i = a
  · have la : l ≠ a := by omega
    have := second l lr lj la
    rw [ia]
    omega
  have := second i ir ij ia
  have := top.ge l lr lj
  omega

#print axioms Lift.no_zero_batch
