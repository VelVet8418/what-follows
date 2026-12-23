import SixRun
namespace Transfers.Six
open Batch

variable {m R v q h : Nat} {c x y : Row m} {r j k l i a b t : Fin m} {V : Int}

noncomputable abbrev test (c : Row m) (R : Nat) (V : Int) := voteN c 3 3 (↑R - 1) V

def base (c : Row m) (r : Fin m) (v : Nat) (i : Fin m) := c i - (if i = r then v else 0)

theorem base_off (c : Row m) (v : Nat) (ne : i ≠ r) : base c r v i = c i := by
  simp [base,ne]

theorem base_step (c : Row m) (r i : Fin m) {v w : Nat} (le : v ≤ w) :
    base c r v i ≤ base c r w i + (w-v) := by
  unfold base
  split <;> omega

structure Pack (c : Row m) (R : Nat) (r : Fin m) (v : Nat)
    (j : Fin m) (q : Nat) (k : Fin m) (h : Nat) (x : Row m) : Prop where
  ok : Feasible c R x
  jr : j ≠ r
  kr : k ≠ r
  jk : j ≠ k
  xr : x r = v
  xj : x j = q
  xk : x k = h
  sum : v+q+h=R

theorem pack (jr : j ≠ r) (kr : k ≠ r) (jk : j ≠ k)
    (vr : v ≤ c r) (qj : q ≤ c j) (hk : h ≤ c k) (sum : v+q+h=R) :
    ∃ x, Pack c R r v j q k h x := by
  let x : Row m := fun i => if i = r then v else if i = j then q else if i = k then h else 0
  have xr : x r = v := by simp [x]
  have xj : x j = q := by simp [x,jr]
  have xk : x k = h := by simp [x,kr,jk.symm]
  refine ⟨x,⟨?_,?_⟩,jr,kr,jk,xr,xj,xk,sum⟩
  · intro i
    unfold x
    split
    · rename_i e; exact e ▸ vr
    split
    · rename_i e; exact e ▸ qj
    split
    · rename_i e; exact e ▸ hk
    exact Nat.zero_le _
  rw [total_supported (E := [r,j,k]) (by simp [jr.symm,kr.symm,jk]) (by
    intro i miss
    simp at miss
    simp [x,miss])]
  simp [xr,xj,xk]
  omega

theorem Pack.off (d : Pack c R r v j q k h x) (ij : i ≠ j) (ik : i ≠ k) (ir : i ≠ r) :
    x i = 0 := by
  apply Gap.outside_zero (U := [r,j,k]) (by simp [d.jr.symm,d.kr.symm,d.jk]) _ (by simp [ij,ik,ir])
  rw [d.ok.2,← d.sum]
  simp [d.xr,d.xj,d.xk]
  omega

theorem Pack.idle (d : Pack c R r v j q k h x) (ij : i ≠ j) (ik : i ≠ k) :
    other c x i = base c r v i := by
  by_cases ir : i = r
  · simp [other,base,ir,d.xr]
  simp [other,base,d.off ij ik ir,ir]

theorem Pack.yj (d : Pack c R r v j q k h x) : other c x j = c j-q := by simp [other,d.xj]
theorem Pack.yk (d : Pack c R r v j q k h x) : other c x k = c k-h := by simp [other,d.xk]

theorem Pack.yes (d : Pack c R r v j q k h x) (ia : i ≠ a) (ib : i ≠ b) (ab : a ≠ b)
    (hi : V < ↑(other c x i + other c x a + other c x b)) : test c R V x = true := by
  apply voteN_true.mpr
  constructor
  · refine ⟨[r,j,k],by simp [d.jr.symm,d.kr.symm,d.jk],rfl,?_⟩
    have := d.sum
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,d.xr,d.xj,d.xk]
    omega
  refine ⟨[i,a,b],by simp [ia,ib,ab],rfl,?_⟩
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

theorem Pack.edge (d : Pack c R r v j q k h x) (q2 : 2 ≤ q) (h2 : 2 ≤ h)
    (yes : test c R V x = true) : Edge c R (test c R V) r v j k :=
  ⟨x,d.ok,d.xr,yes,by rw [d.xj]; exact q2,by rw [d.xk]; exact h2⟩

#print axioms Pack.yes
