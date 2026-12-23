import SevenPropagate
namespace Transfers.Seven.Strict
set_option maxHeartbeats 8000000
variable {z e J A a b c d L K T q u G i j k x t f v w l : Nat} {p : Nat → Nat}

theorem Jump.guard (g : Game z e J A a b c d L K T p)
    (h : Jump z e J A a b c d L K T q u L) (pick : p q = 1)
    (he : e ≥ K) (hb : b > K) :
    a < A ∧ a-u+(J-q)+c+d ≤ K ∧ J-q < A-L ∧ c < A-L ∧ d < A-L ∧
    (u=L+1 → a-u+(J-q)+c+d = K) := by
  have bad := h.swapFail g pick
  have := h.ua; have := g.ha; have := g.pc; have := g.pd
  have hu := (h.classify g.ha g.pb g.pc g.pd g.lp).2.2.2
  have yes := (h.pass (x := L) (by omega) (Nat.zero_le b) (Nat.zero_le c) (Nat.zero_le d) (by omega)).2
  unfold Low at yes bad
  omega

theorem boundaryBad (hl : 0<L) (hf : f>0) (he : e ≥ K) (hb : b > K)
    (ha : L+1 ≤ a) (haA : a < A) (pc : 0<c) (pd : 0<d)
    (eq : a-(L+1)+f+c+d=K) (sf : f < A-L) (sc : c < A-L) (sd : d < A-L) :
    ¬Low K e (f-1) (A-L) (a-(L-1)) (b-1) c d := by
  unfold Low
  omega

theorem Jump.full (g : Game z e J A a b c d L K T p)
    (h : Jump z e J A a b c d L K T q u L) (pick : p q = 1)
    (he : e ≥ K) (hb : b > K) (last : q=J ∨ u=L+1) : q = J := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨_,hz,hq,hu⟩ := h.classify g.ha g.pb g.pc g.pd g.lp
  obtain ⟨ha,_,sf,sc,sd,sat⟩ := h.guard g pick he hb
  have := h.sum; have := h.ua; have := h.jq; have := g.lp
  have := g.pb; have := g.pc; have := g.pd
  have eq := sat (by omega)
  have impossible := boundaryBad g.lp (by omega) he hb (by omega) ha g.pc g.pd (by omega) sf sc sd
  rw [show J-q-1 = J-(q+1) by omega] at impossible
  have fail : Fit J A a b c d T (q+1) L (L-1) 1 0 0 := by unfold Fit; omega
  have no : ¬Win z e J A a b c d L K (q+1) L (L-1) 1 0 0 := fun h' => impossible h'.2
  have fit₁ : Fit J A a b c d T (q+1) (L-1) L 1 0 0 := by unfold Fit; omega
  have fit₂ : Fit J A a b c d T (q+1) L (L-1) 0 1 0 := by unfold Fit; omega
  have yes₁ : Win z e J A a b c d L K (q+1) (L-1) L 1 0 0 := by
    unfold Win Low
    constructor <;> omega
  have yes₂ : Win z e J A a b c d L K (q+1) L (L-1) 0 1 0 := by
    unfold Win Low
    constructor <;> omega
  by_cases pick' : p (q+1)=0 ∨ p (q+1)=1
  · exact no (g.run fit₂ fail yes₂ (by omega) (by omega) (by omega) (by omega) (by omega))
  exact no (g.run fit₁ fail yes₁ (by omega) (by omega) (by omega) (by omega) (by omega))

theorem Jump.extreme (g : Game z e J A a b c d L K T p)
    (h : Jump z e J A a b c d L K T q u G) (pick : p q = 1)
    (he : e ≥ K) (hb : b > K) :
    p J = 1 ∧ ∃ v, Jump z e J A a b c d L K T J v L := by
  obtain ⟨p',v,h'⟩ := h.endpoint g pick
  have := h'.sum
  have := (h'.classify g.ha g.pb g.pc g.pd g.lp).2.2.2
  have fin := h'.full g p' he hb (by omega)
  rw [fin] at h' p'
  exact ⟨p',v,h'⟩

#print axioms Jump.extreme
