import StrictBase
namespace Transfers.Six.Strict
set_option maxHeartbeats 4000000
variable {z e J A a b c L K T H q u G i j k x t d f v w : Nat} {p : Nat → Nat}

theorem Jump.small (g : Game z e J A a b c L K T H p)
    (h : Jump z e J A a b c L K T p q u G) : G+2 ≤ A := by
  have := g.Aa
  have := h.ua
  have := h.up
  have := h.room
  apply Classical.byContradiction
  intro bad
  let n := min b (G-(A-1))
  let m := G-(A-1)-n
  have bn : n ≤ b := by unfold n; omega
  have cm : m ≤ c := by unfold m n; omega
  have sum : A-1+n+m = G := by unfold m n; omega
  obtain ⟨l,r⟩ := h.pass (Nat.sub_le A 1) bn cm sum
  apply h.fail (Nat.le_refl A) bn cm (by omega)
  exact ⟨l.move (by omega) (by omega), r.move (by omega) (by omega)⟩

theorem forced {X : Nat} (px : X > 0) (pb : b > 0) (pc : c > 0) (yes : Low K e f X d b c)
    (no₁ : ¬Low K e f (X-1) (d+1) b c)
    (no₂ : ¬Low K e f X (d+1) (b-1) c)
    (no₃ : ¬Low K e f X (d+1) b (c-1)) :
    e+f+d=K ∧ Big X e f d ∧ Big b e f d ∧ Big c e f d := by
  unfold Low at *
  unfold Big
  omega

theorem firstMoves (hl : 0 < L) (hu : 0 < u) (bad : ¬Strong z L q u G)
    (old : Low L z q G u 0 0) (more : G > L → Low L z q (G-1) u 1 0) :
    Low L z q (G+1) (u-1) 0 0 ∧ Low L z q G (u-1) 1 0 := by
  unfold Strong at bad
  by_cases h : G > L
  · specialize more h
    unfold Low at *
    constructor <;> omega
  unfold Low at old ⊢
  constructor <;> omega

theorem Jump.classify (g : Game z e J A a b c L K T H p)
    (h : Jump z e J A a b c L K T p q u G) :
    Strong z L q u G ∨ Third e J A a b c K q u G := by
  by_cases good : Strong z L q u G
  · exact .inl good
  right
  have := h.ua
  have := h.up
  have := g.bp
  have := g.cp
  have := h.small g
  obtain ⟨l,r⟩ := h.pass (x := G) (by omega) (Nat.zero_le b) (Nat.zero_le c) (by omega)
  obtain ⟨l₁,l₂⟩ := firstMoves g.lp h.up good l (fun hg =>
    (h.pass (x := G-1) (by omega) (by omega) (Nat.zero_le c) (by omega)).1)
  apply forced (by omega) (by omega) (by omega) r
  · intro v
    apply h.fail (x := G+1) (by omega) (Nat.zero_le b) (Nat.zero_le c) (by omega)
    unfold Win
    rw [show a-(u-1)=a-u+1 by omega,show A-(G+1)=A-G-1 by omega]
    exact ⟨l₁,v⟩
  · intro v
    apply h.fail (x := G) (j := 1) (by omega) (by omega) (Nat.zero_le c) (by omega)
    unfold Win
    rw [show a-(u-1)=a-u+1 by omega]
    exact ⟨l₂,v⟩
  intro v
  apply h.fail (x := G) (k := 1) (by omega) (Nat.zero_le b) (by omega) (by omega)
  unfold Win
  rw [show a-(u-1)=a-u+1 by omega]
  exact ⟨l₂.bc,v⟩
#print axioms Jump.classify
