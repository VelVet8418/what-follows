import SevenStep
namespace Transfers.Seven.Strict
set_option maxHeartbeats 8000000
variable {z e J A a b c d L K T q u G i j k x t f v w l : Nat} {p : Nat → Nat}

theorem Game.propagate (g : Game z e J A a b c d L K T p)
    (hz : z ≥ L) (hq : q ≥ L) (hu : u > L)
    (fit : Fit J A a b c d T q x u j k l) (sx : x ≤ L) (cnt : j+k+l ≤ 1)
    (s : x+j+k+l=L) (yes : Win z e J A a b c d L K q x u j k l) :
    p q = 1 ∧ Jump z e J A a b c d L K T q u L := by
  have pick := g.force hz hq hu fit sx cnt s yes
  have ff := fit
  unfold Fit at ff
  have := g.lp; have := g.ha; have := g.pb
  refine ⟨pick,by omega,by omega,by omega,by omega,by omega,?_,?_⟩
  · intro X Y Z W hx hy hz' hw hsum
    apply g.run fit _ yes (by omega) (by omega) (by omega) (by omega) (by omega)
    unfold Fit; omega
  intro X Y Z W hx hy hz' hw hsum passed
  have start : Fit J A a b c d T q X (u-1) Y Z W := by unfold Fit; omega
  have stop : Fit J A a b c d T q L (u-1) 1 0 0 := by unfold Fit; omega
  have result := g.run start stop passed (by omega) (by omega) (by omega) (by omega) (by omega)
  exact splitBad g.lp hz hq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) result.1

theorem Jump.next (g : Game z e J A a b c d L K T p)
    (h : Jump z e J A a b c d L K T q u L) (pick : p q = 1) (jq : q<J) (up : L+1<u) :
    p (q+1) = 1 ∧ Jump z e J A a b c d L K T (q+1) (u-1) L := by
  obtain ⟨_,hz,hq,hu⟩ := h.classify g.ha g.pb g.pc g.pd g.lp
  have := h.ua; have := g.ha; have := g.lp; have := h.sum
  have := g.pb; have := g.pc; have := g.pd
  have old := (h.pass (x := L) (by omega) (Nat.zero_le b) (Nat.zero_le c) (Nat.zero_le d) (by omega)).2
  have bad := h.swapFail g pick
  have win := restore (by omega) hu h.ua g.ha g.pb g.pc g.pd old bad
  rw [show J-q-1 = J-(q+1) by omega,show a-u+1=a-(u-1) by omega,
    show A-L+1=A-(L-1) by omega] at win
  have main : ∀ {x j k l}, x ≤ A → j ≤ b → k ≤ c → l ≤ d → j+k+l ≤ 1 → x+j+k+l=L →
      Low K e (J-(q+1)) (A-x) (a-(u-1)) (b-j) (c-k) (d-l) →
      p (q+1) = 1 ∧ Jump z e J A a b c d L K T (q+1) (u-1) L := by
    intro x j k l hx hj hk hl cnt eq ok
    have fit : Fit J A a b c d T (q+1) x (u-1) j k l := by unfold Fit; omega
    apply g.propagate hz (by omega) (by omega) fit (by omega) cnt eq
    exact ⟨by unfold Low; omega, ok⟩
  rcases win with h0 | h1 | h2 | h3
  · exact main (x := L) (j := 0) (k := 0) (l := 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h0
  · exact main (x := L-1) (j := 1) (k := 0) (l := 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h1
  · exact main (x := L-1) (j := 0) (k := 1) (l := 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h2
  exact main (x := L-1) (j := 0) (k := 0) (l := 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h3

theorem Jump.endpoint (g : Game z e J A a b c d L K T p)
    (h : Jump z e J A a b c d L K T q u G) (pick : p q = 1) :
    p (min J (T-2*L-1)) = 1 ∧ ∃ v, Jump z e J A a b c d L K T (min J (T-2*L-1)) v L := by
  generalize hm : J-q = m
  induction m generalizing q u G with
  | zero =>
    obtain ⟨eq,_,_,hu⟩ := h.classify g.ha g.pb g.pc g.pd g.lp
    subst G
    have := h.sum; have := h.jq
    rw [show min J (T-2*L-1) = q by omega]
    exact ⟨pick,u,h⟩
  | succ n ih =>
    obtain ⟨eq,_,_,hu⟩ := h.classify g.ha g.pb g.pc g.pd g.lp
    subst G
    have := h.sum; have := h.jq
    by_cases bound : L+1<u
    · obtain ⟨p',h'⟩ := h.next g pick (by omega) bound
      exact ih h' p' (by omega)
    rw [show min J (T-2*L-1) = q by omega]
    exact ⟨pick,u,h⟩

#print axioms Jump.endpoint
