import FourShapes
import TwoBatch

/-!
# A four-question tree, except at z = 1

The first answer fixes the remaining mass m. The only branch needing
five readings is z = 1, m = 3. There the last two readings tell whether
the unit outside a full E or F lies on G,H instead of B,C,D.
-/
namespace Transfers.Four

private def onTail (m i e f g h : Nat) : Prop :=
  m ≤ i+e ∨ m ≤ i+f ∨ m ≤ i+g ∨ m ≤ i+h

private def useTwo (m i : Nat) : Bool := decide (i+2 = m)
private def full (e f : Nat) : Bool := decide (e = 2 ∨ f = 2)
private def otherTwo (w m i j k : Nat) : Bool :=
  decide ((w ≤ m ∧ j+k = m) ∨ (i+1 = m ∧ j+k = 0))

private def middle (w m i j k e f : Nat) : Bool :=
  if useTwo m i then full e f else otherTwo w m i j k

private theorem middle_iff {w m i j k e f g h : Nat}
    (big : 3 ≤ w) (sum : i+j+k+e+f+g+h = m) (lt : i < m)
    (he : e ≤ 2) (hf : f ≤ 2) (hg : g ≤ 1) (hh : h ≤ 1) :
    middle w m i j k e f = true ↔ (w ≤ m ∧ m ≤ j+k) ∨ onTail m i e f g h := by
  unfold middle useTwo full otherTwo onTail
  split <;> simp only [decide_eq_true_eq] at * <;> omega

private def above (p : Rise) (t b c d m : Nat) : Bool :=
  decide (17+p.sum+t ≤ b+c+d ∨ (13+p.b+p.c ≤ m ∧ m ≤ b+c) ∨
    (11+p.b+p.d ≤ m ∧ m ≤ b+d) ∨ (9+p.c+p.d ≤ m ∧ m ≤ c+d))

private def light (z b c d : Nat) := decide (b+c+d+z ≤ 1)

private def few (z m e f : Nat) : Bool :=
  decide ((m = 3 ∧ z = 0 ∧ (e = 2 ∨ f = 2)) ∨ (m = 4 ∧ z ≤ 1 ∧ e+f = 4))

private def extra (e f gh : Nat) : Bool :=
  decide ((e = 2 ∨ f = 2) ∧ e+f+gh = 3)

def test (p : Rise) (t z : Nat) (x : Row 8) : Bool :=
  let m := 17+p.sum+t-x 0
  if 9+p.b ≤ m ∧ m ≤ 10+p.b then middle (9+p.c+p.d) m (x 1) (x 2) (x 3) (x 4) (x 5)
  else if 7+p.c ≤ m ∧ m ≤ 8+p.c then middle (11+p.b+p.d) m (x 2) (x 1) (x 3) (x 4) (x 5)
  else if 5+p.d ≤ m ∧ m ≤ 6+p.d then middle (13+p.b+p.c) m (x 3) (x 1) (x 2) (x 4) (x 5)
  else if 5 ≤ m then above p t (x 1) (x 2) (x 3) m
  else if m ≤ 2 then light z (x 1) (x 2) (x 3)
  else if z = 1 ∧ m = 3 then extra (x 4) (x 5) (x 6+x 7)
  else few z m (x 4) (x 5)

private theorem grouped (p : Rise) (x : Row 8) (m : Nat) :
    (∃ w ∈ large, w.2 + (w.1.map (delta p)).sum ≤ m ∧ m ≤ (w.1.map x).sum) ↔
    (13+p.b+p.c ≤ m ∧ m ≤ x 1+x 2) ∨ (11+p.b+p.d ≤ m ∧ m ≤ x 1+x 3) ∨ (9+p.c+p.d ≤ m ∧ m ≤ x 2+x 3) ∨
    (9+p.b ≤ m ∧ onTail m (x 1) (x 4) (x 5) (x 6) (x 7)) ∨
    (7+p.c ≤ m ∧ onTail m (x 2) (x 4) (x 5) (x 6) (x 7)) ∨
    (5+p.d ≤ m ∧ onTail m (x 3) (x 4) (x 5) (x 6) (x 7)) := by
  have a : delta p 1 = p.b := rfl
  have b : delta p 2 = p.c := rfl
  have c : delta p 3 = p.d := rfl
  have e : delta p 4 = 0 := rfl
  have f : delta p 5 = 0 := rfl
  have g : delta p 6 = 0 := rfl
  have h : delta p 7 = 0 := rfl
  simp [large,onTail,a,b,c,e,f,g,h,Nat.add_assoc]
  grind only

set_option maxHeartbeats 2000000 in
theorem result_eq {p : Rise} {t z : Nat} {x : Row 8} (ok : OK p t z x) : result p t z x = test p t z x := by
  rw [Bool.eq_iff_iff,classify ok,Good,grouped]
  obtain ⟨ha,_,hb,hc,hd,he,hf,hg,hh⟩ := facts ok
  have eq : 17+p.sum+t-x 0 = rest x := by omega
  simp only [test,eq]
  generalize hm : rest x = m
  unfold rest at hm
  have bc := p.bc
  have cd := p.cd
  unfold Rise.sum at *
  split
  · rw [middle_iff (g := x 6) (h := x 7) (by omega) hm (by omega) he hf hg hh]
    simp only [onTail,Small]
    omega
  split
  · rw [middle_iff (g := x 6) (h := x 7) (by omega) (by omega) (by omega) he hf hg hh]
    simp only [onTail,Small]
    omega
  split
  · rw [middle_iff (g := x 6) (h := x 7) (by omega) (by omega) (by omega) he hf hg hh]
    simp only [onTail,Small]
    omega
  split
  · rw [above,decide_eq_true_eq]
    have none (i a : Nat) (hi : i < a) (skip : ¬(a ≤ m ∧ m ≤ a+1)) :
        ¬ (a ≤ m ∧ onTail m i (x 4) (x 5) (x 6) (x 7)) := by
      unfold onTail
      omega
    have x1 := none (x 1) (9+p.b) (by omega) (by omega)
    have x2 := none (x 2) (7+p.c) (by omega) (by omega)
    have x3 := none (x 3) (5+p.d) (by omega) (by omega)
    have small : ¬ Small m (x 4) (x 5) := by unfold Small; omega
    simp only [small, x1, x2, x3, and_false, false_or, or_false, Rise.sum]
  split
  · simp only [light,decide_eq_true_eq,Small]
    omega
  split
  · simp only [extra,decide_eq_true_eq,Small]
    omega
  simp only [few,decide_eq_true_eq,Small]
  omega

private def turn (w m : Nat) (i j k : Fin 8) : Tree 8 :=
  .ask i fun v =>
    if useTwo m v then .ask 4 fun e => .ask 5 fun f => .leaf (full e f)
    else .ask j fun p => .ask k fun q => .leaf (otherTwo w m v p q)

private theorem turn_run (x : Row 8) (w m : Nat) (i j k : Fin 8) :
    (turn w m i j k).eval x = middle w m (x i) (x j) (x k) (x 4) (x 5) ∧
      ((turn w m i j k).path x).length = 3 := by
  cases h : useTwo m (x i) <;> simp [turn,Tree.eval,Tree.path,middle,h]

def depth (z : Nat) := if z = 1 then 5 else 4

def plan (p : Rise) (t z : Nat) : Tree 8 :=
  .ask 0 fun a =>
    let m := 17+p.sum+t-a
    if 9+p.b ≤ m ∧ m ≤ 10+p.b then turn (9+p.c+p.d) m 1 2 3
    else if 7+p.c ≤ m ∧ m ≤ 8+p.c then turn (11+p.b+p.d) m 2 1 3
    else if 5+p.d ≤ m ∧ m ≤ 6+p.d then turn (13+p.b+p.c) m 3 1 2
    else if 5 ≤ m then
      .ask 1 fun b => .ask 2 fun c => .ask 3 fun d => .leaf (above p t b c d m)
    else if m ≤ 2 then .ask 1 fun b => .ask 2 fun c => .ask 3 fun d => .leaf (light z b c d)
    else if z = 1 ∧ m = 3 then
      .ask 4 fun e => .ask 5 fun f => .ask 6 fun g => .ask 7 fun h => .leaf (extra e f (g+h))
    else .ask 4 fun e => .ask 5 fun f => .leaf (few z m e f)

theorem run (p : Rise) (t z : Nat) (x : Row 8) :
    (plan p t z).eval x = test p t z x ∧ ((plan p t z).path x).length ≤ depth z := by
  simp only [plan,test,Tree.eval,Tree.path,List.length_cons]
  generalize 17+p.sum+t-x 0 = m
  have bound : 4 ≤ depth z := by unfold depth; split <;> decide
  split
  · have hx := turn_run x (9+p.c+p.d) m 1 2 3
    exact ⟨hx.1,by rw [hx.2]; exact bound⟩
  split
  · have hx := turn_run x (11+p.b+p.d) m 2 1 3
    exact ⟨hx.1,by rw [hx.2]; exact bound⟩
  split
  · have hx := turn_run x (13+p.b+p.c) m 3 1 2
    exact ⟨hx.1,by rw [hx.2]; exact bound⟩
  split
  · simp [Tree.eval,Tree.path,bound]
  split
  · simp [Tree.eval,Tree.path,bound]
  split
  · rename_i h
    simp [Tree.eval,Tree.path,depth,h.1]
  exact ⟨rfl,show 3 ≤ depth z from by omega⟩

theorem adaptive (p : Rise) (t z : Nat) : AdaptiveAtMost (cap p t z) (17+p.sum+t) (result p t z) (depth z) :=
  ⟨plan p t z,fun x h => (run p t z x).1.trans (result_eq h).symm,fun x _ => (run p t z x).2⟩

theorem fixed (p : Rise) (t z : Nat) : Sufficient (cap p t z) (17+p.sum+t) (result p t z) [0,1,2,3,4,5] := by
  intro x y hx hy agree
  rw [result_eq hx,result_eq hy]
  have a := (facts hx).all
  have b := (facts hy).all
  unfold rest at a b
  have same : x 6+x 7 = y 6+y 7 := by
    rw [agree 0 (by decide),agree 1 (by decide),agree 2 (by decide),agree 3 (by decide),
        agree 4 (by decide),agree 5 (by decide)] at a
    omega
  unfold test
  rw [agree 0 (by decide),agree 1 (by decide),agree 2 (by decide),agree 3 (by decide),
      agree 4 (by decide),agree 5 (by decide),same]

#print axioms result_eq
#print axioms adaptive
#print axioms fixed

end Transfers.Four
