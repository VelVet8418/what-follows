import SevenUni
namespace Transfers.Seven.Strict
set_option maxHeartbeats 8000000
variable {z e J A a b c d L K T H q u G i j k x t f v w l : Nat} {p r : Nat → Nat}

theorem Finish.bounds (s : Finish z e J A a b c d L K T p u)
    (t' : Finish e z J A b a c d K L H r v)
    (total : T+H=J+A+a+b+c+d) :
    A>2*L ∧ J>a ∧ a>L ∧ a-u ≤ K := by
  have := s.jump.sum; have := s.jump.ua; have := s.info
  have := t'.jump.sum; have := t'.jump.ua; have := t'.info
  obtain ⟨le,budget,_,_,_,_⟩ := s.jump.guard s.game s.pick (by omega) (by omega)
  have big : b>L := by
    apply Classical.byContradiction
    intro bad
    have fit : Fit J A a b c d T J u (L-b) b 0 0 := by unfold Fit; omega
    apply s.lower (by omega) fit
    unfold Win Low
    constructor <;> omega
  have gap : A-u-L+c+d>K := by
    apply Classical.byContradiction
    intro bad
    have fit : Fit J A a b c d T J (min A (u+L)) 0 (u+L-A) 0 0 := by unfold Fit; omega
    apply s.lower (by omega) fit
    unfold Win Low
    constructor <;> omega
  omega

theorem Finish.noUni (s : Finish z e J A a b c d L K T p u)
    (t' : Finish e z J A b a c d K L H r v)
    (total : T+H=J+A+a+b+c+d) (h : Uni z e J A a b c d L K T q x G) : False := by
  have rev : H+T=J+A+b+a+c+d := by omega
  obtain ⟨al,ja,la,ak⟩ := s.bounds t' total
  obtain ⟨bk,jb,kb,bl⟩ := t'.bounds s rev
  have := h.room; have := h.sum; have := h.jq; have := h.xa
  have := s.jump.sum; have := t'.jump.sum
  have := s.info; have := t'.info
  let W := a+b+c+d-G
  have sum : G+W=a+b+c+d := by unfold W; omega
  have dual := h.dual sum total
  obtain ⟨big,left⟩ := h.large s
  obtain ⟨other,right⟩ := dual.large t'
  have one : q<L → W<q := by
    intro small
    apply Classical.byContradiction
    intro bad
    exact h.shift t' total ja la bl big small (by omega)
  have two : J-q<K → G<J-q := by
    intro small
    apply Classical.byContradiction
    intro bad
    exact dual.shift s rev jb kb ak other small (by omega)
  omega

theorem Game.noUni (g : Game z e J A a b c d L K T p)
    (f' : Game e z J A b a c d K L H r)
    (total : T+H=J+A+a+b+c+d)
    (first : Jump z e J A a b c d L K T q u G) (pa : p q = 1)
    (second : Jump e z J A b a c d K L H t v w) (pb : r t = 1)
    {m n o : Nat} (h : Uni z e J A a b c d L K T m n o) : False := by
  have := first.classify g.ha g.pb g.pc g.pd g.lp
  have := second.classify f'.ha f'.pb f'.pc f'.pd f'.lp
  have := first.ua; have := second.ua
  unfold Strong at *
  obtain ⟨p',u',first'⟩ := first.extreme g pa (by omega) (by omega)
  obtain ⟨r',v',second'⟩ := second.extreme f' pb (by omega) (by omega)
  have s : Finish z e J A a b c d L K T p u' := ⟨g,first',p',f'.lp⟩
  have t' : Finish e z J A b a c d K L H r v' := ⟨f',second',r',g.lp⟩
  exact s.noUni t' total h

#print axioms Game.noUni
