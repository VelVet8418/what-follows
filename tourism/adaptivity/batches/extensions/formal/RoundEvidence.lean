import RoundBarrier
import RoundPeaks

/-!
# Adversary certificates

A base-32 digit 0 leaves the corresponding position free; digit a+1
specifies reply a. Endpoints store their actual digits, with no offset.
The first position is always the least significant digit. The checker
only needs the decoded rows, so injectivity of the encoding is unnecessary.
-/
namespace Transfers.Rounds
variable {m d z w v : Nat} {x : Row m} {i j : Fin m} {g : Game m}

def digit (a : Nat) (i : Fin m) := a / 32^i.val % 32

def inside (m z w : Nat) : Bool := (List.finRange m).all fun i =>
  digit z i == 0 || digit z i == digit w i

def holds (z : Nat) (x : Row m) : Prop := ∀ i, digit z i ≠ 0 → x i + 1 = digit z i

theorem holds.up (h : holds w x) (sub : inside m z w = true) : holds z x := by
  intro i ne
  have a := List.all_eq_true.mp sub i (List.mem_finRange i)
  simp only [Bool.or_eq_true,beq_iff_eq] at a
  have eq := a.resolve_left ne
  rw [eq] at ne ⊢
  exact h i ne

namespace Game

def region (g : Game m) (z : Nat) (x : Row m) :=
  Feasible g.c g.R x ∧ holds z x

theorem pinned (g : Game m) (i : Fin m) (known : ¬digit z i = 0) :
    Pinned (g.region z) i := by
  refine ⟨digit z i-1, fun x hx => ?_⟩
  have := hx.2 i known
  omega

def endTest (g : Game m) (z : Nat) (x : Row m) (t : Bool) :=
  ((List.finRange m).all fun i =>
    decide (x i ≤ g.c i) && (digit z i == 0 || x i+1 == digit z i)) &&
  ((List.finRange m).map x).sum == g.R && g.label x == t

theorem endTest_ok {t : Bool} (enough : 3 ≤ m) (checked : g.endTest z x t = true) :
    g.region z x ∧ g.f x = t := by
  simp only [endTest,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    beq_iff_eq] at checked
  have at' (i : Fin m) := checked.1.1 i (List.mem_finRange i)
  exact ⟨⟨⟨fun i => (at' i).1,checked.1.2⟩,fun i h => (at' i).2.resolve_left h⟩,
    (g.label_eq enough x).symm.trans checked.2⟩

/-- Strong tickets exclude depth d. Weak ones exclude d reads in d−1 lists. -/
structure Ticket (g : Game m) (d : Nat) where
  code : Nat
  weak : Bool
  proof : if weak then Need (g.region code) g.f d else ¬ Seq (g.region code) g.f d

def leaf (g : Game m) (weak : Bool) (z a b : Nat)
    (checked : (decide (3 ≤ m) && g.endTest z (digit a) true &&
      g.endTest z (digit b) false) = true) : Ticket g (if weak then 1 else 0) := by
  refine ⟨z,weak,?_⟩
  simp only [Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨ha,yes⟩ := endTest_ok checked.1.1 checked.1.2
  obtain ⟨hb,no⟩ := endTest_ok checked.1.1 checked.2
  have mix : ¬Same (g.region z) g.f := by
    intro same
    have eq := same _ _ ha hb
    rw [yes,no] at eq
    contradiction
  cases weak
  · exact fun run => mix (depth_zero.mp run)
  exact Need.one.mpr mix

namespace Ticket
variable (a : Ticket g d)

theorem need : Need (g.region a.code) g.f d := by
  have h := a.proof
  split at h
  · exact h
  exact Need.of_fail h

theorem strong (h : a.weak = false) : ¬Seq (g.region a.code) g.f d := by
  simpa [h] using a.proof

def meets (z : Nat) (i : Fin m) :=
  (digit a.code i != 0) && inside m z a.code

theorem reply_ok (test : a.meets z i = true) :
    ∀ x, g.region a.code x → reply (g.region z) i (digit a.code i-1) x := by
  rw [meets,Bool.and_eq_true,bne_iff_ne] at test
  intro x hx
  have eq := hx.2 i test.1
  exact ⟨⟨hx.1,hx.2.up test.2⟩,by omega⟩

theorem bar (test : a.meets z i = true) (h : a.weak = false) :
    Bars (g.region z) g.f d i := by
  exact ⟨_,fun ok => a.strong h (ok.weaken (a.reply_ok test) (Nat.le_refl _))⟩

theorem block (test : a.meets z i = true) (other : digit a.code j ≠ 0)
    (h : a.weak = false) : Blocks (g.region z) g.f d i j := by
  refine ⟨digit a.code i-1,digit a.code j-1,fun win => a.strong h
    (win.weaken ?_ (Nat.le_refl _))⟩
  intro x hx
  have eq := hx.2 j other
  exact ⟨a.reply_ok test x hx,by omega⟩

end Ticket
#print axioms leaf
#print axioms Ticket.block
end Game
end Transfers.Rounds
