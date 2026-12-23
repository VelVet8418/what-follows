import LargeBatch
namespace Transfers.Six
open Batch
variable {m R v : Nat} {c x y : Row m} {r j k l i a b : Fin m}
variable {f : Row m → Bool} {p : Nat → Fin m} {next : Nat → Tree m}

structure Run (c : Row m) (R : Nat) (f : Row m → Bool)
    (r : Fin m) (v : Nat) (k : Fin m) (p : Nat → Fin m) : Prop where
  kr : k ≠ r
  pr : ∀ n, p n ≠ r
  pk : ∀ n, p n ≠ k
  tree : Branch c R f r v k p

theorem normalize (size : 6 ≤ m) (run : Branch c R f r v k p) :
    ∃ j q, Run c R f r v j q := by
  obtain ⟨j,q,jr,br⟩ : ∃ j q, j ≠ r ∧ Branch c R f r v j q := by
    by_cases h : k = r
    · subst k
      obtain ⟨j,jr,_,_⟩ := spare size r r r
      refine ⟨j,fun _ => p v,jr,?_⟩
      intro x y hx hy xr yr _ same
      apply run x y hx hy xr yr (xr.trans yr.symm)
      rw [xr]
      exact same
    exact ⟨k,p,h,run⟩
  obtain ⟨l,lr,lj,_⟩ := spare size r j j
  let z (n : Nat) := if q n ∈ [r,j] then l else q n
  refine ⟨j,z,jr,?_,?_,?_⟩
  · intro n
    unfold z
    split
    · exact lr
    · rename_i h; simp at h; exact h.1
  · intro n
    unfold z
    split
    · exact lj
    · rename_i h; simp at h; exact h.2
  intro x y hx hy xr yr same last
  apply br x y hx hy xr yr same
  by_cases h : q (x j) ∈ [r,j]
  · simp at h
    rcases h with e|e
    · rw [e,xr,yr]
    rw [e,same]
  simpa only [z,ite_eq_right h] using last

theorem get_run (size : 6 ≤ m) (sol : (Tree.ask r next).Solves c R f)
    (depth : (Tree.ask r next).Within c R 3) (v : Nat) :
    ∃ j q, Run c R f r v j q := by
  obtain ⟨k,p,br⟩ := extract sol depth v
  exact normalize size br

theorem Run.budget (run : Run c R f r v k p) (tight : Tight R f)
    (pos : ∀ i, 0 < c i) (size : 6 ≤ m) (hx : Feasible c R x) (xr : x r = v)
    (yes : f x = true) (seen : x r > 0 ∨ x k > 0 ∨ x (p (x k)) > 0) :
    R ≤ 3 + (x r-1) + (x k-1) + (x (p (x k))-1) := by
  have h := run.tree.accept xr hx yes
  have b := fun i => budget_three (k := i) tight pos size run.kr.symm
    (run.pr (x k)).symm (run.pk (x k)).symm hx h
  rcases seen with u|u|u
  · exact b r (by simp) u
  · exact b k (by simp) u
  exact b _ (by simp) u

theorem Run.required (run : Run c R f r v k p) (tight : Tight R f)
    (pos : ∀ i, 0 < c i) (size : 6 ≤ m) (hx : Feasible c R x) (xr : x r = v)
    (yes : f x = true) (pv : 0 < v) (ir : i ≠ r) (big : 2 ≤ x i)
    (rest : x r + x i < R) : k = i ∨ p (x k) = i := by
  by_cases ki : k = i
  · exact .inl ki
  by_cases pi : p (x k) = i
  · exact .inr pi
  have le := run.budget tight pos size hx xr yes (.inl (by omega))
  have sub := subtotal_le (E := [r,k,p (x k),i]) (by
    simp [run.kr.symm,(run.pr (x k)).symm,(run.pk (x k)).symm,ir.symm,ki,pi]) x
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at sub
  have := hx.2
  omega

theorem Run.edge (run : Run c R f r v k p) (tight : Tight R f)
    (pos : ∀ i, 0 < c i) (size : 6 ≤ m) (hx : Feasible c R x) (xr : x r = v)
    (yes : f x = true) (pv : 0 < v) (ir : i ≠ r) (jr : j ≠ r)
    (ij : i ≠ j) (bi : 2 ≤ x i) (bj : 2 ≤ x j) : k = i ∨ k = j := by
  have sub := subtotal_le (E := [r,i,j]) (by simp [ir.symm,jr.symm,ij]) x
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at sub
  have := hx.2
  rcases run.required tight pos size hx xr yes pv ir bi (by omega) with u|u
  · exact .inl u
  rcases run.required tight pos size hx xr yes pv jr bj (by omega) with w|w
  · exact .inr w
  exact False.elim (ij (u.symm.trans w))

def Edge (c : Row m) (R : Nat) (f : Row m → Bool) (r : Fin m) (v : Nat) (a b : Fin m) :=
  ∃ x, Feasible c R x ∧ x r = v ∧ f x = true ∧ 2 ≤ x a ∧ 2 ≤ x b

theorem no_triangle (tight : Tight R f) (pos : ∀ i, 0 < c i) (size : 6 ≤ m)
    (sol : (Tree.ask r next).Solves c R f) (depth : (Tree.ask r next).Within c R 3)
    (pv : 0 < v) (ar : a ≠ r) (br : b ≠ r) (jr : j ≠ r)
    (ab : a ≠ b) (ja : j ≠ a) (jb : j ≠ b)
    (e₁ : Edge c R f r v j a) (e₂ : Edge c R f r v j b) (e₃ : Edge c R f r v a b) : False := by
  obtain ⟨k,p,run⟩ := get_run size sol depth v
  have hit : ∀ i l, i ≠ r → l ≠ r → i ≠ l → Edge c R f r v i l → k = i ∨ k = l := by
    rintro i l ir lr il ⟨x,hx,xr,yes,bi,bl⟩
    exact run.edge tight pos size hx xr yes pv ir lr il bi bl
  have := hit j a jr ar ja e₁
  have := hit j b jr br jb e₂
  have := hit a b ar br ab e₃
  omega

#print axioms no_triangle
