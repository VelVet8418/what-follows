import Std
namespace Transfers.Seven.Strict
set_option maxHeartbeats 6000000
variable {z e J A a b c d L K T H q u G i j k x t f v w l : Nat}

def Low (L z q x i j k l : Nat) : Prop :=
  z+q+x+i ≤ L ∨
  z+q+x+j ≤ L ∨
  z+q+x+k ≤ L ∨
  z+q+x+l ≤ L ∨
  z+q+i+j ≤ L ∨
  z+q+i+k ≤ L ∨
  z+q+i+l ≤ L ∨
  z+q+j+k ≤ L ∨
  z+q+j+l ≤ L ∨
  z+q+k+l ≤ L ∨
  z+x+i+j ≤ L ∨
  z+x+i+k ≤ L ∨
  z+x+i+l ≤ L ∨
  z+x+j+k ≤ L ∨
  z+x+j+l ≤ L ∨
  z+x+k+l ≤ L ∨
  z+i+j+k ≤ L ∨
  z+i+j+l ≤ L ∨
  z+i+k+l ≤ L ∨
  z+j+k+l ≤ L ∨
  q+x+i+j ≤ L ∨
  q+x+i+k ≤ L ∨
  q+x+i+l ≤ L ∨
  q+x+j+k ≤ L ∨
  q+x+j+l ≤ L ∨
  q+x+k+l ≤ L ∨
  q+i+j+k ≤ L ∨
  q+i+j+l ≤ L ∨
  q+i+k+l ≤ L ∨
  q+j+k+l ≤ L ∨
  x+i+j+k ≤ L ∨
  x+i+j+l ≤ L ∨
  x+i+k+l ≤ L ∨
  x+j+k+l ≤ L ∨
  i+j+k+l ≤ L

theorem Low.bc (h : Low L z q x i j k l) : Low L z q x i k j l := by
  unfold Low at *
  omega
theorem Low.bd (h : Low L z q x i j k l) : Low L z q x i l k j := by
  unfold Low at *
  omega
theorem Low.move (h : Low L z q x i j k l)
    (s : t+v ≤ x+i) (s' : min t v ≤ min x i) : Low L z q t v j k l := by
  unfold Low at *
  omega

def Win (z e J A a b c d L K q x i j k l : Nat) : Prop :=
  Low L z q x i j k l ∧ Low K e (J-q) (A-x) (a-i) (b-j) (c-k) (d-l)

structure Jump (z e J A a b c d L K T q u G : Nat) : Prop where
  jq : q ≤ J
  up : 0 < u
  ua : u ≤ a
  sum : T=q+u+G
  room : G+1 ≤ A+b+c+d
  pass : ∀ {x j k l}, x ≤ A → j ≤ b → k ≤ c → l ≤ d → x+j+k+l = G → Win z e J A a b c d L K q x u j k l
  fail : ∀ {x j k l}, x ≤ A → j ≤ b → k ≤ c → l ≤ d → x+j+k+l = G+1 → ¬Win z e J A a b c d L K q x (u-1) j k l

def Strong (z L q u G : Nat) := G=L ∧ z ≥ L ∧ q ≥ L ∧ u>L

theorem Jump.small (ha : a ≤ A) (h : Jump z e J A a b c d L K T q u G) : G+2 ≤ A := by
  have := h.ua
  have := h.up
  have := h.room
  apply Classical.byContradiction
  intro bad
  let n := min b (G-(A-1))
  let m := min c (G-(A-1)-n)
  let r := G-(A-1)-n-m
  have bn : n ≤ b := by unfold n; omega
  have cm : m ≤ c := by unfold m; omega
  have dr : r ≤ d := by unfold r m n; omega
  have sum : A-1+n+m+r = G := by unfold r m n; omega
  obtain ⟨l₁,l₂⟩ := h.pass (Nat.sub_le A 1) bn cm dr sum
  apply h.fail (Nat.le_refl A) bn cm dr (by omega)
  exact ⟨l₁.move (by omega) (by omega), l₂.move (by omega) (by omega)⟩

theorem forced {X : Nat} (px : X > 0) (pb : b > 0) (pc : c > 0) (pd : d > 0)
    (yes : Low K e f X i b c d)
    (no₁ : ¬Low K e f (X-1) (i+1) b c d)
    (no₂ : ¬Low K e f X (i+1) (b-1) c d)
    (no₃ : ¬Low K e f X (i+1) b (c-1) d)
    (no₄ : ¬Low K e f X (i+1) b c (d-1)) : False := by
  unfold Low at *
  omega

theorem firstMoves (hl : 0 < L) (hu : 0 < u) (bad : ¬Strong z L q u G)
    (old : Low L z q G u 0 0 0) (more : G > L → Low L z q (G-1) u 1 0 0) :
    Low L z q (G+1) (u-1) 0 0 0 ∧ Low L z q G (u-1) 1 0 0 := by
  unfold Strong at bad
  by_cases h : G > L
  · specialize more h
    unfold Low at *
    constructor <;> omega
  unfold Low at old ⊢
  constructor <;> omega

theorem Jump.classify (ha : a ≤ A) (pb : 0 < b) (pc : 0 < c) (pd : 0 < d) (hl : 0 < L)
    (h : Jump z e J A a b c d L K T q u G) : Strong z L q u G := by
  apply Classical.byContradiction
  intro bad
  have := h.ua
  have := h.up
  have := h.small ha
  obtain ⟨l₁,r⟩ := h.pass (x := G) (by omega) (Nat.zero_le b) (Nat.zero_le c) (Nat.zero_le d) (by omega)
  obtain ⟨f₁,f₂⟩ := firstMoves hl h.up bad l₁ (fun hg =>
    (h.pass (x := G-1) (by omega) (by omega) (Nat.zero_le c) (Nat.zero_le d) (by omega)).1)
  apply forced (by omega) pb pc pd r
  · intro v
    apply h.fail (x := G+1) (j := 0) (k := 0) (l := 0) (by omega) (by omega) (by omega) (by omega) (by omega)
    unfold Win
    rw [show a-(u-1)=a-u+1 by omega,show A-(G+1)=A-G-1 by omega]
    exact ⟨f₁,v⟩
  · intro v
    apply h.fail (x := G) (j := 1) (k := 0) (l := 0) (by omega) (by omega) (by omega) (by omega) (by omega)
    unfold Win
    rw [show a-(u-1)=a-u+1 by omega]
    exact ⟨f₂,v⟩
  · intro v
    apply h.fail (x := G) (j := 0) (k := 1) (l := 0) (by omega) (by omega) (by omega) (by omega) (by omega)
    unfold Win
    rw [show a-(u-1)=a-u+1 by omega]
    exact ⟨f₂.bc,v⟩
  · intro v
    apply h.fail (x := G) (j := 0) (k := 0) (l := 1) (by omega) (by omega) (by omega) (by omega) (by omega)
    unfold Win
    rw [show a-(u-1)=a-u+1 by omega]
    exact ⟨f₂.bd,v⟩
#print axioms Jump.classify
