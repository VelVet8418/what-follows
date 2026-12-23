import SixPositive
namespace Transfers.Six
open Batch

variable {m R q h s u : Nat} {c x y : Row m} {r j k l i a b t : Fin m} {V : Int}
variable {p : Nat → Fin m}

structure Empty (c : Row m) (R : Nat) (V : Int) (r j : Fin m) (p : Nat → Fin m) : Prop where
  run : Run c R (test c R V) r 0 j p
  size : 6 ≤ m
  pos : ∀ i, 0 < c i
  unique : ∀ i l, i ≠ r → l ≠ r → i ≠ l → c i ≠ c l

theorem Pack.witness (d : Pack c R j q k h l u x) (yes : test c R V x = true) :
    ∃ W, Wit (other c x) V W := by
  obtain ⟨W,nd,len,hi⟩ := d.yes_iff.mp yes
  exact ⟨W,nd,len,hi⟩

theorem Pack.down (d : Pack c R j q k h l u x)
    (e : Pack c R j q k (h-1) l (u+1) y) (hp : 0 < h)
    {W : List (Fin m)} (w : Wit (other c x) V W) (bad : test c R V y ≠ true) :
    l ∈ W ∧ k ∉ W ∧ ↑(W.map (other c x)).sum = V+1 := by
  apply w.lost d.jk.symm _ _ _ (fun good => bad (e.yes_iff.mpr good))
  · rw [d.yk,e.yk]
    have := e.ok.1 l
    rw [e.xk] at this
    omega
  · rw [d.yj,e.yj]
    have := d.ok.1 k
    rw [d.xj] at this
    omega
  intro i il ik
  rw [d.idle ik il,e.idle ik il]
  exact Nat.le_refl _

theorem Pack.exchange (d : Pack c R j q k h l u x) : Pack c R j q l u k h x :=
  ⟨d.ok,d.kr,d.jr,d.jk.symm,d.xr,d.xk,d.xj,by have := d.sum; omega⟩

theorem Pack.cycle (d : Pack c R j q k h l u x) : Pack c R k h l u j q x :=
  ⟨d.ok,d.jk.symm,d.jr.symm,d.kr,d.xj,d.xk,d.xr,by have := d.sum; omega⟩

theorem Pack.replay (d : Pack c R j q k h l u x) (e : Pack c R j q k h a s y)
    (rj : r ≠ j) (rk : r ≠ k) (rl : r ≠ l) (ra : r ≠ a)
    (run : Run c R (test c R V) r 0 j p) (pk : p q = k) (yes : test c R V x = true) :
    test c R V y = true := by
  rw [← run.tree x y d.ok e.ok (d.off rk rl rj) (e.off rk ra rj)
    (d.xr.trans e.xr.symm) (by rw [d.xr,pk,d.xj,e.xj])]
  exact yes

theorem Empty.lower (d : Empty c R V r j p) (hx : Feasible c R x)
    (xr : x r = 0) (xj : x j = q) (qp : 0 < q) (room : q+3 ≤ R)
    (yes : test c R V x = true) : R ≤ q+x (p q)+1 := by
  have le := d.run.budget (vote_tight c R 3 V) d.pos d.size hx xr yes (.inr (.inl (by omega)))
  rw [xj] at le
  omega

theorem Empty.large_spare (d : Empty c R V r j p) (k : Fin m) :
    ∃ l, l ≠ r ∧ l ≠ j ∧ l ≠ k ∧ 2 ≤ c l := by
  obtain ⟨a,ar,aj,ak⟩ := spare d.size r j k
  obtain ⟨b,_,miss⟩ := untouched (Q := [r,j,k,a]) (List.nodup_finRange m) (by
    have := d.size; simp; omega)
  simp at miss
  have := d.pos a
  have := d.pos b
  have := d.unique b a miss.1 ar miss.2.2.2
  by_cases h : 2 ≤ c a
  · exact ⟨a,ar,aj,ak,h⟩
  exact ⟨b,miss.1,miss.2.1,miss.2.2.1,by omega⟩

theorem Empty.pin (d : Empty c R V r j p) (dx : Pack c R j q k h l u x)
    (kr : k ≠ r) (lr : l ≠ r) (qp : 0 < q) (big : 2 ≤ h)
    (yes : test c R V x = true) (room : 3 ≤ h+u) : p q = k := by
  have lo := d.lower dx.ok (dx.off kr.symm lr.symm d.run.kr.symm) dx.xr qp
    (by have := dx.sum; omega) yes
  by_cases eq : p q = k
  · exact eq
  have := dx.sum
  by_cases alt : p q = l
  · rw [alt,dx.xk] at lo; omega
  rw [dx.off eq alt (d.run.pk q)] at lo
  omega

#print axioms Empty.pin
