import Std
namespace Transfers.Six.Strict
set_option maxHeartbeats 4000000
variable {z e J A a b c L K T H q u G i j k x t d f v w : Nat} {p : Nat → Nat}

def Low (L z q x i j k : Nat) : Prop :=
  z+q+x ≤ L ∨
  z+q+i ≤ L ∨
  z+q+j ≤ L ∨
  z+q+k ≤ L ∨
  z+x+i ≤ L ∨
  z+x+j ≤ L ∨
  z+x+k ≤ L ∨
  z+i+j ≤ L ∨
  z+i+k ≤ L ∨
  z+j+k ≤ L ∨
  q+x+i ≤ L ∨
  q+x+j ≤ L ∨
  q+x+k ≤ L ∨
  q+i+j ≤ L ∨
  q+i+k ≤ L ∨
  q+j+k ≤ L ∨
  x+i+j ≤ L ∨
  x+i+k ≤ L ∨
  x+j+k ≤ L ∨
  i+j+k ≤ L

theorem Low.ab (h : Low L z q x i j k) : Low L z q x j i k := by
  unfold Low at *
  omega
theorem Low.bc (h : Low L z q x i j k) : Low L z q x i k j := by
  unfold Low at *
  omega

theorem Low.move (h : Low L z q x i j k)
    (s : t+d ≤ x+i) (s' : min t d ≤ min x i) : Low L z q t d j k := by
  unfold Low at *
  omega

def Win (z e J A a b c L K q x i j k : Nat) : Prop :=
  Low L z q x i j k ∧ Low K e (J-q) (A-x) (a-i) (b-j) (c-k)

def Fit (J A a b c T q x i j k : Nat) : Prop :=
  q ≤ J ∧ x ≤ A ∧ i ≤ a ∧ j ≤ b ∧ k ≤ c ∧ q+x+i+j+k = T

structure Game (z e J A a b c L K T H : Nat) (p : Nat → Nat) : Prop where
  Jp : 0 < J
  ap : 0 < a
  bp : 0 < b
  cp : 0 < c
  Aa : A > a
  Ab : A > b
  Ac : A > c
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  lp : 0 < L
  kp : 0 < K
  sum : T+H=J+A+a+b+c
  range : ∀ q, p q = A ∨ p q = a ∨ p q = b ∨ p q = c
  run : ∀ {q x i j k y d t w}, Fit J A a b c T q x i j k → Fit J A a b c T q y d t w →
    Win z e J A a b c L K q x i j k →
    (p q = A → x = y) → (p q = a → i = d) → (p q = b → j = t) → (p q = c → k = w) →
    Win z e J A a b c L K q y d t w

structure Jump (z e J A a b c L K T : Nat) (p : Nat → Nat) (q u G : Nat) : Prop where
  pick : p q = a
  jq : q ≤ J
  up : 0 < u
  ua : u ≤ a
  sum : T=q+u+G
  room : G+1 ≤ A+b+c
  pass : ∀ {x j k}, x ≤ A → j ≤ b → k ≤ c → x+j+k = G → Win z e J A a b c L K q x u j k
  fail : ∀ {x j k}, x ≤ A → j ≤ b → k ≤ c → x+j+k = G+1 → ¬Win z e J A a b c L K q x (u-1) j k

def Strong (z L q u G : Nat) := G=L ∧ z ≥ L ∧ q ≥ L ∧ u>L
def Big (n e f d : Nat) := n>e ∧ n>f ∧ n ≥ d+2
def Third (e J A a b c K q u G : Nat) :=
  e+(J-q)+(a-u)=K ∧ Big (A-G) e (J-q) (a-u) ∧ Big b e (J-q) (a-u) ∧ Big c e (J-q) (a-u)
