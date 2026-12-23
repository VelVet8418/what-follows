import EightSupports
import TwoBatch

/-!
# Five sequential readings

Read D first. A low D routes the next pair to A,E and a high D to
B,C. The two remaining questions depend on this second pair of answers.
-/
namespace Transfers.Eight

@[simp] theorem cap0 (t z : Nat) : cap t z 0 = 9+2*t+z := by
  change 9 + 2 * t + 1 * z = _
  omega
@[simp] theorem cap1 (t z : Nat) : cap t z 1 = 7+t+z := by
  change 7 + 1 * t + 1 * z = _
  omega
@[simp] theorem cap2 (t z : Nat) : cap t z 2 = 7+t+z := by
  change 7 + 1 * t + 1 * z = _
  omega
@[simp] theorem cap3 (t z : Nat) : cap t z 3 = 6+t := by
  change 6 + 1 * t + 0 * z = _
  omega
@[simp] theorem cap4 (t z : Nat) : cap t z 4 = 3 := by
  change 3 + 0 * t + 0 * z = _
  omega
@[simp] theorem cap5 (t z : Nat) : cap t z 5 = 2 := by
  change 2 + 0 * t + 0 * z = _
  omega
@[simp] theorem cap6 (t z : Nat) : cap t z 6 = 2 := by
  change 2 + 0 * t + 0 * z = _
  omega
@[simp] theorem cap7 (t z : Nat) : cap t z 7 = 1 := by
  change 1 + 0 * t + 0 * z = _
  omega

private def left (t z d a e b c : Nat) : Bool :=
  decide (d = 0 ∧ e = 3 ∧ (b = 7+t+z ∨ c = 7+t+z) ∧ a + b + c = 10+2*t+z)

private def small (t z d a e f g : Nat) : Bool :=
  decide ((d ≤ 1 ∧ a = 9+2*t+z ∧ e = 3) ∨
    (d = 0 ∧ ((a + e = 11+2*t+z ∧ (f = 2 ∨ g = 2)) ∨ (a = 9+2*t+z ∧ e = 0 ∧ f + g = 4))))

private def right (t z d b c a e : Nat) : Bool :=
  decide ((b = 0 ∨ c = 0) ∧
    ((12+2*t+z ≤ d + b + c ∧ a = 0 ∧ e = 0) ∨
     (d + b + c = 10+2*t+z ∧ e = 3 ∧ (d = 3+t ∨ d = 6+t)) ∨
     (d = 6+t ∧ a = 4+t+z ∧ e = 3)))

def test (t z : Nat) (x : Row 8) : Bool :=
  if x 3 ≤ 2 then
    if x 0 = 0 ∨ x 0 = 3+t then left t z (x 3) (x 0) (x 4) (x 1) (x 2)
    else small t z (x 3) (x 0) (x 4) (x 5) (x 6)
  else
    if (x 1 = 0 ∨ x 2 = 0) ∧ x 3 + x 1 + x 2 = 11+2*t+z then decide (x 5 = 2 ∨ x 6 = 2)
    else right t z (x 3) (x 1) (x 2) (x 0) (x 4)

private theorem loose {t z : Nat} {x : Row 8} (i j k : Cell) (h : [i,j,k] ∈ plain)
    (v : 13+2*t+z ≤ x i + x j + x k) : Good t z x :=
  .inl ⟨_,h,by simp; omega⟩

private theorem filled {t z : Nat} {x : Row 8} (i j k p q : Cell) (n : Nat)
    (h : ([i,j,k],[p,q]) ∈ locked) (eq : cap t z p + cap t z q = n)
    (a : 13+2*t+z ≤ x i + x j + x k) (b : x p + x q = n) : Good t z x :=
  .inr ⟨_,h,by simp; omega,by simp; omega⟩

set_option maxHeartbeats 5000000 in
theorem result_eq {t z : Nat} {x : Row 8} (ok : OK t z x) : result t z x = test t z x := by
  rw [Bool.eq_iff_iff,classify ok]
  have total : x 0 + (x 1 + (x 2 + (x 3 + (x 4 + (x 5 + (x 6 + x 7)))))) = 13+2*t+z := by
    have sum := ok.2
    rw [Transfers.total,show List.finRange 8 = [0,1,2,3,4,5,6,7] by decide] at sum
    simpa using sum
  have h0 : x 0 ≤ 9+2*t+z := by simpa using ok.1 0
  have h1 : x 1 ≤ 7+t+z := by simpa using ok.1 1
  have h2 : x 2 ≤ 7+t+z := by simpa using ok.1 2
  have h3 : x 3 ≤ 6+t := by simpa using ok.1 3
  have h4 : x 4 ≤ 3 := by simpa using ok.1 4
  have h5 : x 5 ≤ 2 := by simpa using ok.1 5
  have h6 : x 6 ≤ 2 := by simpa using ok.1 6
  have h7 : x 7 ≤ 1 := by simpa using ok.1 7
  constructor
  · intro good
    -- Each of the 28 sufficient supports must be accepted on its actual path.
    simp [Good,plain,locked] at good
    unfold test
    rcases good with (h|h|h|h|h|h|h|h|h|h) | (h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h)
    all_goals split <;> split <;> simp only [left,small,right,decide_eq_true_eq] <;> omega
  -- Conversely, exhibit a support for every positive answer.
  unfold test
  split
  · split
    · rename_i a
      simp only [left,decide_eq_true_eq]
      rintro ⟨_,_,bc,_⟩
      rcases a with ha | ha <;> rcases bc with hb | hc
      · exact filled 1 2 4 1 4 (10+t+z) (by decide) (by simp <;> omega) (by omega) (by omega)
      · exact filled 1 2 4 2 4 (10+t+z) (by decide) (by simp <;> omega) (by omega) (by omega)
      · exact filled 0 1 4 1 4 (10+t+z) (by decide) (by simp <;> omega) (by omega) (by omega)
      · exact filled 0 2 4 2 4 (10+t+z) (by decide) (by simp <;> omega) (by omega) (by omega)
    simp only [small,decide_eq_true_eq]
    rintro (h | ⟨_,(⟨_,fg⟩|h)⟩)
    · have other : 1 ≤ x 1 ∨ 1 ≤ x 2 ∨ 1 ≤ x 3 ∨ 1 ≤ x 5 ∨ 1 ≤ x 6 ∨ 1 ≤ x 7 := by omega
      rcases other with v|v|v|v|v|v
      · exact filled 0 1 4 0 4 (12+2*t+z) (by decide) (by simp <;> omega) (by omega) (by omega)
      · exact filled 0 2 4 0 4 (12+2*t+z) (by decide) (by simp <;> omega) (by omega) (by omega)
      · exact filled 0 3 4 0 4 (12+2*t+z) (by decide) (by simp <;> omega) (by omega) (by omega)
      · exact loose 0 4 5 (by decide) (by omega)
      · exact loose 0 4 6 (by decide) (by omega)
      · exact loose 0 4 7 (by decide) (by omega)
    · rcases fg with hf | hg
      · exact loose 0 4 5 (by decide) (by omega)
      · exact loose 0 4 6 (by decide) (by omega)
    · exact loose 0 5 6 (by decide) (by omega)
  split
  · rename_i h
    simp only [decide_eq_true_eq]
    intro fg
    rcases h.1 with hb | hc <;> rcases fg with hf | hg
    · exact loose 2 3 5 (by decide) (by omega)
    · exact loose 2 3 6 (by decide) (by omega)
    · exact loose 1 3 5 (by decide) (by omega)
    · exact loose 1 3 6 (by decide) (by omega)
  simp only [right,decide_eq_true_eq]
  rintro ⟨bc,(large | ⟨_,_,d⟩ | h)⟩
  · have other : 13+2*t+z ≤ x 3 + x 1 + x 2 + x 5 ∨ 13+2*t+z ≤ x 3 + x 1 + x 2 + x 6 ∨
        13+2*t+z ≤ x 3 + x 1 + x 2 + x 7 := by omega
    rcases bc with hb | hc <;> rcases other with v|v|v
    · exact loose 2 3 5 (by decide) (by omega)
    · exact loose 2 3 6 (by decide) (by omega)
    · exact loose 2 3 7 (by decide) (by omega)
    · exact loose 1 3 5 (by decide) (by omega)
    · exact loose 1 3 6 (by decide) (by omega)
    · exact loose 1 3 7 (by decide) (by omega)
  · rcases bc with hb | hc <;> rcases d with hd | hd
    · exact filled 2 3 4 2 4 (10+t+z) (by decide) (by simp <;> omega) (by omega) (by omega)
    · exact filled 2 3 4 3 4 (9+t) (by decide) (by simp <;> omega) (by omega) (by omega)
    · exact filled 1 3 4 1 4 (10+t+z) (by decide) (by simp <;> omega) (by omega) (by omega)
    · exact filled 1 3 4 3 4 (9+t) (by decide) (by simp <;> omega) (by omega) (by omega)
  · exact filled 0 3 4 3 4 (9+t) (by decide) (by simp <;> omega) (by omega) (by omega)

def plan (t z : Nat) : Tree 8 :=
  .ask 3 fun d =>
    if d ≤ 2 then
      .ask 0 fun a => .ask 4 fun e =>
        if a = 0 ∨ a = 3+t then .ask 1 fun b => .ask 2 fun c => .leaf (left t z d a e b c)
        else .ask 5 fun f => .ask 6 fun g => .leaf (small t z d a e f g)
    else
      .ask 1 fun b => .ask 2 fun c =>
        if (b = 0 ∨ c = 0) ∧ d + b + c = 11+2*t+z then
          .ask 5 fun f => .ask 6 fun g => .leaf (decide (f = 2 ∨ g = 2))
        else .ask 0 fun a => .ask 4 fun e => .leaf (right t z d b c a e)

theorem run (t z : Nat) (x : Row 8) : (plan t z).eval x = test t z x ∧ ((plan t z).path x).length = 5 := by
  unfold plan test
  by_cases low : x 3 ≤ 2
  · by_cases h : x 0 = 0 ∨ x 0 = 3+t <;> simp [Tree.eval,Tree.path,low,h]
  · by_cases h : (x 1 = 0 ∨ x 2 = 0) ∧ x 3 + x 1 + x 2 = 11+2*t+z <;>
      simp [Tree.eval,Tree.path,low,h]

theorem adaptive (t z : Nat) : AdaptiveAtMost (cap t z) (13+2*t+z) (result t z) 5 := by
  exact ⟨plan t z,fun x h => (run t z x).1.trans (result_eq h).symm,
    fun x _ => Nat.le_of_eq (run t z x).2⟩

theorem fixed (t z : Nat) : Sufficient (cap t z) (13+2*t+z) (result t z) [0,1,2,3,4,5,6] := by
  intro x y hx hy agree
  rw [result_eq hx,result_eq hy]
  unfold test
  rw [agree 0 (by decide),
      agree 1 (by decide),
      agree 2 (by decide),
      agree 3 (by decide),
      agree 4 (by decide),
      agree 5 (by decide),
      agree 6 (by decide)]

#print axioms result_eq
#print axioms adaptive
#print axioms fixed

end Transfers.Eight
