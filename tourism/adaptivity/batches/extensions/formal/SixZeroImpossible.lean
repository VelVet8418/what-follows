import SixZeroBase
namespace Transfers.Six
open Batch

variable {m R v q h u : Nat} {c x y : Row m} {r j k l i a b t : Fin m} {V : Int}
variable {p : Nat → Fin m}

theorem Zero.limit (z : Zero c R V r v j p a u) (ka : p 0 ≠ a)
    (jt : j ≠ t) (at' : a ≠ t) (kt : p 0 ≠ t) :
    ↑(c j+(c a-2)+base c r v t) ≤ V := by
  have := z.top.ge _ (z.d.run.pr 0) (z.d.run.pk 0)
  have := z.fit
  have := z.u2
  have := z.sum
  obtain ⟨x,dx⟩ := pack z.top.ar (z.d.run.pr 0) ka.symm z.vr
    (show 2 ≤ c a by omega) (show u-1 ≤ c (p 0) by omega) (show v+2+(u-1)=R by omega)
  apply Int.le_of_not_gt
  intro gt
  have yes : test c R V x = true := by
    apply dx.yes z.top.aj.symm jt at'
    rw [dx.idle z.top.aj.symm (z.d.run.pk 0).symm,base_off _ _ z.d.run.kr,
      dx.yj,dx.idle at'.symm kt.symm]
    exact gt
  have lo := z.forced dx.ok dx.xr (dx.off z.top.aj.symm (z.d.run.pk 0).symm z.d.run.kr) yes
  rw [dx.xk] at lo
  omega

theorem Zero.unit (z : Zero c R V r v j p a u) (ka : p 0 ≠ a)
    (nq : ¬Quiet c V r v j (p 0)) (dx : Pack c R r v j q (p 0) 1 x)
    (dy : Pack c R r v j q a 1 y) (yes : test c R V x = true)
    (no : test c R V y ≠ true) : False := by
  obtain ⟨W,nd,len,high⟩ := dx.yes_iff.mp yes
  have w : Wit (other c x) V W := ⟨nd,len,high⟩
  have mk := dx.exclude dy ka no w
  have mem : j ∈ W := Classical.byContradiction (fun mj => nq (dx.avoids w mj mk))
  obtain ⟨i,l,ji,jl,il,hi,hl,sum⟩ := w.split mem
  have ik : i ≠ p 0 := fun e => mk (e ▸ hi)
  have lk : l ≠ p 0 := fun e => mk (e ▸ hl)
  obtain ⟨t,jt,at',kt,le⟩ := z.top.choose ji.symm ik jl.symm lk il v
  rw [dx.yj,dx.idle ji.symm ik,dx.idle jl.symm lk] at sum
  have bound := z.limit ka jt at' kt
  have := z.sum
  have := z.u2
  have := dx.sum
  have := dx.ok.1 j
  have := dx.xj
  omega

theorem Zero.large (z : Zero c R V r v j p a u) (ka : p 0 ≠ a)
    (nq : ¬Quiet c V r v j (p 0)) (strict : c (p 0) < c a)
    (dx : Pack c R r v j q a h x) (dy : Pack c R r v j q (p 0) h y)
    (qp : 0 < q) (yes : test c R V x = true) (no : test c R V y ≠ true) : False := by
  obtain ⟨W,nd,len,high⟩ := dx.yes_iff.mp yes
  have w : Wit (other c x) V W := ⟨nd,len,high⟩
  have ma := dx.exclude dy ka.symm no w
  have mem : p 0 ∈ W := by
    apply Classical.byContradiction
    intro mk
    apply no
    apply dy.yes_iff.mpr
    apply (w.mono (y := other c y) ?_).above
    intro i hi
    have eq := (dx.change dy ka.symm).2 i (fun e => ma (e ▸ hi)) (fun e => mk (e ▸ hi))
    exact Nat.le_of_eq eq
  obtain ⟨i,l,ki,kl,il,hi,hl,sum⟩ := w.split mem
  have ia : i ≠ a := fun e => ma (e ▸ hi)
  have la : l ≠ a := fun e => ma (e ▸ hl)
  rw [dx.idle dy.jk.symm ka,base_off _ _ dy.kr] at sum
  have qj := dx.ok.1 j
  rw [dx.xj] at qj
  by_cases ij : i = j
  · subst i
    rw [dx.yj,dx.idle il.symm la] at sum
    have := z.limit ka il la.symm kl
    omega
  by_cases lj : l = j
  · subst l
    rw [dx.yj,dx.idle ij ia] at sum
    have := z.limit ka il.symm ia.symm ki
    omega
  rw [dx.idle ij ia,dx.idle lj la] at sum
  apply nq
  refine ⟨[a,i,l],⟨by simp [ia.symm,la.symm,il],rfl,?_⟩,
    by simp [dx.jk,Ne.symm ij,Ne.symm lj],by simp [ka,ki,kl]⟩
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,base_off c v z.top.ar]
  omega

theorem Zero.impossible (z : Zero c R V r v j p a u)
    (bad : ¬GoodBranch c R (test c R V) r v)
    (unique : ∀ i l, i ≠ r → l ≠ r → i ≠ l → c i ≠ c l) : False := by
  obtain ⟨ka,nq,s,act,sa,sp⟩ := z.facts bad
  have room := Active.room z.d.run act
  have hi := z.top.ge _ (z.d.run.pr 0) (z.d.run.pk 0)
  have strict := unique _ _ (z.d.run.pr 0) z.top.ar ka
  have := z.sum
  have := z.fit
  obtain ⟨x,y,hx,hy,xr,yr,xj,yj,yes,no⟩ := act
  have sj : s ≤ c j := by rw [← xj]; exact hx.1 _
  have ne : x a ≠ y a := by
    intro eq
    exact no ((z.d.run.tree x y hx hy xr yr (xj.trans yj.symm) (by rw [xj,sa,eq])).symm.trans yes)
  have ss := sub3 hy z.d.run.kr z.top.ar z.top.aj
  have amt := z.d.amount hx xr xj yes
  rw [sa] at amt
  by_cases zero : x a = 0
  · have unit : y a = 1 := by omega
    have dy : Pack c R r v j s a 1 y := ⟨hy,z.d.run.kr,z.top.ar,z.top.aj.symm,yr,yj,unit,by omega⟩
    obtain ⟨l,dl⟩ := pack z.d.run.kr (z.d.run.pr 0) (z.d.run.pk 0).symm z.vr sj (z.d.pos _) dy.sum
    apply z.unit ka nq dl dy _ no
    rw [← z.d.run.tree x l hx dl.ok xr dl.xr (xj.trans dl.xj.symm) (by
      rw [xj,sa,zero,dl.off z.top.aj ka.symm z.top.ar])]
    exact yes
  have dx : Pack c R r v j s a (x a) x :=
    ⟨hx,z.d.run.kr,z.top.ar,z.top.aj.symm,xr,xj,rfl,by omega⟩
  obtain ⟨l,dl⟩ := pack z.d.run.kr (z.d.run.pr 0) (z.d.run.pk 0).symm z.vr sj
    (show x a ≤ c (p 0) by omega) dx.sum
  apply z.large ka nq (by omega) dx dl sp yes
  intro pass
  by_cases big : x a ≥ 2
  · have budget := z.d.amount dl.ok dl.xr dl.xj pass
    rw [sa,dl.off z.top.aj ka.symm z.top.ar] at budget
    omega
  have ya : y a = 0 := by omega
  apply no
  rw [← z.d.run.tree l y dl.ok hy dl.xr yr (dl.xj.trans yj.symm) (by
    rw [dl.xj,sa,dl.off z.top.aj ka.symm z.top.ar,ya])]
  exact pass

#print axioms Zero.impossible
