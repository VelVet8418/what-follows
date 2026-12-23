import StrictCut
namespace Transfers.Six.Strict
set_option maxHeartbeats 4000000
variable {z e J A a b c L K T H q u G i j k x t d f v w : Nat} {p : Nat → Nat}

def Edge (z e J A a b c L K T : Nat) (p : Nat → Nat) (q u G v : Nat) :=
  (p q = a ∨ p q = v) ∧ (p q = a → Jump z e J A a b c L K T p q u G)

theorem Game.edge (g : Game z e J A a b c L K T H p) {y n m : Nat}
    (hq : q ≤ J) (hu : 0 < u) (ha : u ≤ a) (hs : T=q+u+G)
    (hx : x ≤ A) (hj : j ≤ b) (hk : k ≤ c) (s : x+j+k=G)
    (hy : y ≤ A) (hn : n ≤ b) (hm : m ≤ c) (s' : y+n+m=G+1)
    (pos : Win z e J A a b c L K q x u j k)
    (neg : ¬Win z e J A a b c L K q y (u-1) n m)
    (which : (v=A ∧ j=n ∧ k=m) ∨ (v=b ∧ x=y ∧ k=m) ∨ (v=c ∧ x=y ∧ j=n)) :
    Edge z e J A a b c L K T p q u G v := by
  have h : Fit J A a b c T q x u j k := by unfold Fit; omega
  have h' : Fit J A a b c T q y (u-1) n m := by unfold Fit; omega
  have := g.cut h h' pos neg
  exact ⟨by omega,fun pick => g.jump pick hu s h h' pos neg⟩

theorem Edge.two (h : Edge z e J A a b c L K T p q u G v)
    (h' : Edge z e J A a b c L K T p q u G w) (ne : v ≠ w) : Jump z e J A a b c L K T p q u G := by
  have := h.1; have := h'.1
  exact h.2 (by omega)

theorem strongBad (hz : z ≥ L) (hq : q ≥ L) (hu : u > L)
    (hx : x ≤ L) (hj : j ≤ L) (hk : k ≤ L) (s : x+j+k=L+1) :
    ¬Win z e J A a b c L K q x (u-1) j k := by
  intro h; have l := h.1; unfold Low at l; omega

theorem Game.strongNext (g : Game z e J A a b c L K T H p) (jq : q ≤ J) (ua : u ≤ a) (sum : T=q+u+L)
    (hz : z ≥ L) (hq : q ≥ L) (hu : u > L) (hx : x ≤ A) (hj : j ≤ b) (hk : k ≤ c)
    (s : x+j+k=L) (zero : j=0 ∨ k=0) (pass : Win z e J A a b c L K q x u j k) :
    Jump z e J A a b c L K T p q u L := by
  have := g.Aa; have := g.bp; have := g.cp; have := g.lp
  have edgeA (h : x<A ∧ x<L) : Edge z e J A a b c L K T p q u L A :=
    g.edge (y := (x+1)) (n := j) (m := k) jq (by omega) ua sum hx hj hk s
      (by omega) (by omega) (by omega) (by omega) pass
      (strongBad hz hq hu (by omega) (by omega) (by omega) (by omega)) (by omega)
  have edgeb (h : j<b ∧ j<L) : Edge z e J A a b c L K T p q u L b :=
    g.edge (y := x) (n := (j+1)) (m := k) jq (by omega) ua sum hx hj hk s
      (by omega) (by omega) (by omega) (by omega) pass
      (strongBad hz hq hu (by omega) (by omega) (by omega) (by omega)) (by omega)
  have edgec (h : k<c ∧ k<L) : Edge z e J A a b c L K T p q u L c :=
    g.edge (y := x) (n := j) (m := (k+1)) jq (by omega) ua sum hx hj hk s
      (by omega) (by omega) (by omega) (by omega) pass
      (strongBad hz hq hu (by omega) (by omega) (by omega) (by omega)) (by omega)
  have := g.Ab; have := g.Ac; have := g.bc
  by_cases h : x<A ∧ x<L
  · by_cases h' : j<b ∧ j<L
    · exact (edgeA h).two (edgeb h') (by omega)
    exact (edgeA h).two (edgec (by omega)) (by omega)
  exact (edgeb (by omega)).two (edgec (by omega)) (by omega)

theorem Jump.right (g : Game z e J A a b c L K T H p) (h : Jump z e J A a b c L K T p q u G) (s : Strong z L q u G)
    (hj : q < J) (hu : u > L+1) : Jump z e J A a b c L K T p (q+1) (u-1) L := by
  obtain ⟨rfl,hz,hq,_⟩ := s
  have := h.small g; have := h.ua; have := h.sum
  have old := (h.pass (x := G) (by omega) (Nat.zero_le b) (Nat.zero_le c) (by omega)).2
  obtain ⟨x,j,k,hx,bj,ck,sum,zero,ok⟩ := strongLift old (by omega) g.Ab g.Ac g.lp (by omega) g.bp g.cp
  apply g.strongNext (by omega) (by omega) (by omega) hz (by omega) (by omega) hx bj ck sum zero
  refine ⟨by unfold Low; omega,?_⟩
  rw [show J-(q+1)=J-q-1 by omega,show a-(u-1)=a-u+1 by omega]
  exact ok
#print axioms Jump.right
