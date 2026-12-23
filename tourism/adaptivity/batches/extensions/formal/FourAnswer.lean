import FourWitness
import FourFrame

/-!
# The arithmetic criterion is exact for an arbitrary first reply
-/
namespace Transfers.Rounds.Four
variable {o d u v : Fin 4} {c x y : Row 4} {R L K z w r s : Nat}

def Conflict (c : Row 4) (R L K : Nat) (o d : Fin 4) (z : Nat) :=
  ∃ x y, Feasible c R x ∧ Feasible c R y ∧ x o = z ∧ y o = z ∧ x d = y d ∧
    gate c L K x = true ∧ gate c L K y ≠ true

theorem Conflict.reverse (problem : Conflict c R L K o d z) :
    Conflict c (total c-R) K L o d (c o-z) := by
  obtain ⟨x,y,hx,hy,h₁,h₂,eq,pass,fail⟩ := problem
  refine ⟨_,_,other_feasible hx,other_feasible hy,?_,?_,?_,?_,?_⟩
  · simp [other,h₁]
  · simp [other,h₂]
  · simp [other,eq]
  · rw [gate_flip hx,pass]
  rwa [gate_flip hy]

theorem Cross.real (f : Frame o d u v) (sum : z+w = c o) (mass : z+r = R)
    (h : Cross (c d) (c u) (c v) z w r L K) : Conflict c R L K o d z := by
  obtain ⟨p,i,j,k,l,fit,tot,first,second,fails⟩ := h.clash
  obtain ⟨x,hx,xo,xd,xu,xv⟩ := f.make (c := c) (R := R)
    (z := z) (p := p) (i := i) (j := j) (by omega) (by omega)
  obtain ⟨y,hy,yo,yd,yu,yv⟩ := f.make (c := c) (R := R)
    (z := z) (p := p) (i := k) (j := l) (by omega) (by omega)
  refine ⟨x,y,hx,hy,xo,yo,xd.trans yd.symm,?_,?_⟩
  · rw [gate_true,small_iff f,small_iff f]
    simp only [other]
    omega
  intro h'
  have := (small_iff f).mp (gate_true.mp h').1
  omega

theorem Bad.real (f : Frame o d u v) (sum : z+w = c o) (mass : z+r = R)
    (rest : r+s = c d+c u+c v)
    (h : Bad (c d) (c u) (c v) z w r s L K) : Conflict c R L K o d z := by
  cases h with
  | inl hit => exact hit.real f sum mass
  | inr hit =>
    have cap := f.sum c
    have e := hit.real f (by omega) (show w+s = total c-R by omega)
    have back := e.reverse
    rwa [show total c-(total c-R) = R by omega,show c o-w = z by omega] at back

theorem Frame.arithmetic (f : Frame o d u v) (sum : z+w = c o) (mass : z+r = R)
    (hx : Feasible c R x) (hy : Feasible c R y) (xo : x o = z) (yo : y o = z)
    (same : x d = y d) (yes : gate c L K x = true) (fail : ¬Small y L) :
    Cross (c d) (c u) (c v) z w r L K := by
  have first := (small_iff f).mp (gate_true.mp yes).1
  have second := (small_iff f).mp (gate_true.mp yes).2
  simp only [other] at second
  rw [small_iff f] at fail
  have a := f.sum x
  have b := f.sum y
  have m₁ := hx.2
  have m₂ := hy.2
  have hit : Clash (c d) (c u) (c v) z w r L K (x d) (x u) (x v) (y u) (y v) := by
    refine ⟨⟨hx.1 d,hx.1 u,hx.1 v,hy.1 u,hy.1 v⟩,?_,?_,?_,?_⟩ <;> omega
  exact hit.cross

theorem Conflict.bad (f : Frame o d u v) (sum : z+w = c o) (mass : z+r = R)
    (rest : r+s = c d+c u+c v) (h : Conflict c R L K o d z) :
    Bad (c d) (c u) (c v) z w r s L K := by
  obtain ⟨x,y,hx,hy,xo,yo,same,yes,no⟩ := h
  by_cases fail : ¬Small y L
  · exact .inl (f.arithmetic sum mass hx hy xo yo same yes fail)
  have otherfail : ¬Small (other c y) K :=
    fun high => no (gate_true.mpr ⟨Classical.byContradiction fail,high⟩)
  have cap := f.sum c
  right
  exact f.arithmetic (by omega) (show w+s = total c-R by omega)
    (other_feasible hx) (other_feasible hy) (by unfold other; omega)
    (by unfold other; omega) (by simp [other,same]) (by rw [gate_flip hx,yes]) otherfail

theorem Works.sufficient (f : Frame o d u v) (h : Works (c o) (c d) (c u) (c v) R L K) :
    Sufficient c R (gate c L K) [o,d] := by
  have no (x y : Row 4) (hx : Feasible c R x) (hy : Feasible c R y)
      (agree : Agree [o,d] x y) (yes : gate c L K x = true) : gate c L K y = true := by
    apply Classical.byContradiction
    intro fail
    have issue : Conflict c R L K o d (x o) := ⟨x,y,hx,hy,rfl,(agree o (by simp)).symm,
      agree d (by simp),yes,fail⟩
    have sum : x o+(c o-x o) = c o := Nat.add_sub_of_le (hx.1 o)
    have mass := f.sum x
    have total := hx.2
    have a := hx.1 d
    have b := hx.1 u
    have e := hx.1 v
    have fit : x o+(R-x o) = R := by omega
    have rest : R-x o+(c d+c u+c v-(R-x o)) = c d+c u+c v := by omega
    exact h _ _ _ _ sum fit rest (issue.bad f sum fit rest)
  intro x y hx hy same
  exact Bool.eq_iff_iff.mpr ⟨no x y hx hy same,no y x hy hx (fun i hi => (same i hi).symm)⟩

#print axioms Bad.real
#print axioms Works.sufficient
end Transfers.Rounds.Four
