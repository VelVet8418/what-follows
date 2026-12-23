import StrictPair
namespace Transfers.Six.Strict
set_option maxHeartbeats 4000000
variable {z e J A a b c L K T H q u G i j k x t d f v w : Nat} {p : Nat → Nat}


theorem Jump.guard (g : Game z e J A a b c L K T H p) (h : Jump z e J A a b c L K T p q u G)
    (eq : e+(J-q)+(a-u)=K) (small : G<L) (_le : b ≤ A) :
    b ≥ G+1+e ∧ b ≥ G+1+(J-q) ∧ b ≥ G+1+(a-u+1) := by
  have := h.small g; have := h.up; have := h.ua; have := h.jq
  let j := min b (G+1)
  have hj : j ≤ b ∧ j ≤ G+1 ∧ (j=b ∨ j=G+1) := by unfold j; omega
  have fail := h.fail (x := G+1-j) (j := j) (k := 0) (by omega) (by omega) (by omega) (by omega)
  have bad : ¬Low K e (J-q) (A-(G+1-j)) (a-(u-1)) (b-j) (c-0) :=
    fun ok => fail ⟨by unfold Low; omega,ok⟩
  unfold Low at bad
  omega

theorem positive (g : Game z e J A a b c L K T H p) (s : SFin z e J A a b c L K T p q u) (r : TFin z e J A b a c L K T p v t G) (pos : q>v) : False := by
  obtain ⟨top,small⟩ := positiveBound g s r pos
  have := s.hz; have := s.hq; have := s.hu; have := s.jump.ua; have := s.jump.sum
  have := s.jump.jq; have := g.Aa; have := g.Ab; have := g.Ac; have := g.lp; have := g.kp
  have := g.ab; have := g.ac; have := g.bc; have := g.bp; have := g.cp
  have := r.jump.jq; have := r.jump.sum; have := r.jump.ua; have := r.jump.up
  have := r.terminal; have h := r.third; unfold Third Big at h
  have lo := r.jump.guard g.abSwap r.third.1 small (by omega)
  have lo' := r.jump.bcSwap.guard g.abSwap.bcSwap r.third.1 small (by omega)
  let n := min (q-v) (min a c-G-(b-t)-1)
  have hn : n>0 ∧ n≤q-v ∧ G+(b-t)+n+1 ≤ min a c ∧
      (v+n=q ∨ G+(b-t)+n+1=min a c) := by unfold n; omega
  have eq : e+(J-(v+n))+(b-(t-n))=K := by omega
  have easy : Easy z (v+n) (t-n) L G := .inl (by omega)
  have h' : Jump z e J A b a c L K T p (v+n) (t-n) G := by
    by_cases ac : a>c
    · exact g.abSwap.thirdNext (by omega) (by omega) (by omega) (by omega) eq easy (by omega)
        (by unfold Guard; omega) (by unfold Guard; omega) (by unfold Guard; omega)
    exact (g.abSwap.bcSwap.thirdNext (by omega) (by omega) (by omega) (by omega) eq easy (by omega)
      (by unfold Guard; omega) (by unfold Guard; omega) (by unfold Guard; omega)).bcSwap
  have neq : v+n ≠ q := by
    intro w
    have pick := h'.pick
    rw [w,s.jump.pick] at pick
    exact g.ab pick
  have := h'.guard g.abSwap eq small (by omega)
  have := h'.bcSwap.guard g.abSwap.bcSwap eq small (by omega)
  omega
#print axioms positive
