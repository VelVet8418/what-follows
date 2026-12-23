import SixTop
namespace Transfers.Six
open Batch

variable {m R v q h : Nat} {c x y : Row m} {r j k l i a b t : Fin m} {V : Int}
variable {p : Nat → Fin m}

structure Lift (c : Row m) (R : Nat) (V : Int) (r : Fin m) (v : Nat)
    (j : Fin m) (p : Nat → Fin m) : Prop where
  run : Run c R (test c R V) r v j p
  size : 6 ≤ m
  pos : ∀ i, 0 < c i
  pv : v > 0

def Active (c : Row m) (R : Nat) (V : Int) (r : Fin m) (v : Nat)
    (j : Fin m) (q : Nat) : Prop :=
  ∃ x y, Feasible c R x ∧ Feasible c R y ∧ x r = v ∧ y r = v ∧
    x j = q ∧ y j = q ∧ test c R V x = true ∧ test c R V y ≠ true

theorem outside_pair (run : Run c R (test c R V) r v j p)
    (bad : ¬GoodBranch c R (test c R V) r v) (a b : Fin m) :
    ∃ q, Active c R V r v j q ∧ p q ≠ a ∧ p q ≠ b := by
  apply Classical.byContradiction
  intro none
  apply bad
  refine ⟨[j,a,b],by simp,?_⟩
  intro x y hx hy xr yr same
  have eq := same j (by simp)
  by_cases e : p (x j) ∈ [a,b]
  · exact run.tree x y hx hy xr yr eq (same _ (List.mem_cons_of_mem _ e))
  simp at e
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro yes
    apply Classical.byContradiction
    intro no
    exact none ⟨x j,⟨x,y,hx,hy,xr,yr,rfl,eq.symm,yes,no⟩,e⟩
  intro yes
  apply Classical.byContradiction
  intro no
  exact none ⟨x j,⟨y,x,hy,hx,yr,xr,eq.symm,rfl,yes,no⟩,e⟩

theorem sub3 (hx : Feasible c R x) (jr : j ≠ r) (kr : k ≠ r) (kj : k ≠ j) :
    x r+x j+x k ≤ R := by
  have s := subtotal_le (E := [r,j,k]) (by simp [jr.symm,kr.symm,kj.symm]) x
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at s
  have := hx.2
  omega

theorem Lift.amount (d : Lift c R V r v j p) (hx : Feasible c R x)
    (xr : x r = v) (xj : x j = q) (yes : test c R V x = true) :
    v+q+x (p q) ≤ R ∧ R ≤ v+1+(q-1)+(x (p q)-1)+1 := by
  have s := sub3 hx d.run.kr (d.run.pr q) (d.run.pk q)
  have pv := d.pv
  have le := d.run.budget (vote_tight c R 3 V) d.pos d.size hx xr yes (.inl (by omega))
  rw [xj] at le
  omega

theorem Lift.focus (d : Lift c R V r v j p) (top : Top c r j a)
    (pq : p q ≠ a) (act : Active c R V r v j q) (qp : q > 0)
    (hx : Feasible c R x) (xr : x r = v) (xj : x j = q) (yes : test c R V x = true) :
    0 < x (p q) ∧ Pack c R r v j q (p q) (x (p q)) x := by
  obtain ⟨_,y,_,hy,_,yr,_,yj,_,no⟩ := act
  have ne : x (p q) ≠ y (p q) := by
    intro e
    apply no
    rw [← d.run.tree x y hx hy xr yr (xj.trans yj.symm) (by rw [xj]; exact e)]
    exact yes
  have sub := sub3 hy d.run.kr (d.run.pr q) (d.run.pk q)
  have amt := d.amount hx xr xj yes
  have pk : 0 < x (p q) := by
    apply Nat.pos_of_ne_zero
    intro zero
    have unit : y (p q) = 1 := by omega
    have dy : Pack c R r v j q (p q) 1 y :=
      ⟨hy,d.run.kr,d.run.pr q,(d.run.pk q).symm,yr,yj,unit,by omega⟩
    obtain ⟨z,dz⟩ := pack d.run.kr top.ar top.aj.symm (show v ≤ c r by rw [← xr]; exact hx.1 _)
      (show q ≤ c j by rw [← xj]; exact hx.1 _) (d.pos a) dy.sum
    have good : test c R V z = true := by
      rw [← d.run.tree x z hx dz.ok xr dz.xr (xj.trans dz.xj.symm) (by
        rw [xj,zero,dz.off (d.run.pk q) pq (d.run.pr q)])]
      exact yes
    exact no (dz.prefer dy pq.symm (top.ge _ (d.run.pr q) (d.run.pk q)) good)
  exact ⟨pk,hx,d.run.kr,d.run.pr q,(d.run.pk q).symm,xr,xj,rfl,by omega⟩

theorem Lift.candidate (d : Lift c R V r v j p) (top : Top c r j a)
    (pq : p q ≠ a) (act : Active c R V r v j q) (qp : q > 0) :
    ∃ x h, 0 < h ∧ Pack c R r v j q (p q) h x ∧ test c R V x = true := by
  have act' := act
  obtain ⟨x,_,hx,_,xr,_,xj,_,yes,_⟩ := act'
  have f := d.focus top pq act qp hx xr xj yes
  exact ⟨x,_,f.1,f.2,yes⟩

theorem Lift.only (d : Lift c R V r v j p) (top : Top c r j a)
    (pq : p q ≠ a) (act : Active c R V r v j q) (qp : q > 0)
    (dy : Pack c R r v j q k h y) (miss : p q ≠ k) : test c R V y ≠ true := by
  intro yes
  have := (d.focus top pq act qp dy.ok dy.xr dy.xj yes).1
  rw [dy.off (d.run.pk q) miss (d.run.pr q)] at this
  omega

theorem Lift.quiet_equal {s : Nat} (d : Lift c R V r v j p) (top : Top c r j a)
    (pq : p q ≠ a) (act : Active c R V r v j q) (qp : q > 0)
    (ds : Pack c R r v j s k h y) (quiet : Quiet c V r v j k) (sq : s ≤ q) :
    p q = k := by
  obtain ⟨x,u,_,dx,_⟩ := d.candidate top pq act qp
  have := dx.sum
  have := ds.sum
  have := ds.ok.1 k
  have := ds.xk
  obtain ⟨z,dz⟩ := pack ds.jr ds.kr ds.jk
    (show v ≤ c r by rw [← dx.xr]; exact dx.ok.1 _)
    (show q ≤ c j by rw [← dx.xj]; exact dx.ok.1 _) (show u ≤ c k by omega) dx.sum
  exact Classical.byContradiction (fun miss => d.only top pq act qp dz miss (dz.quiet quiet))

#print axioms Lift.focus
