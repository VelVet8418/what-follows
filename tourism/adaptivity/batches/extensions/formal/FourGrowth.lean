import FourPlan

/-!
# Transporting opposite labels to the growing family

Give a chosen medium column its entire increment in the first row.
Put the rest of the first-row increment at the leader. Choosing the
leader itself puts the entire increment there. Neither row gives up
any units. Each threshold rises by exactly the mass added to its row.
Hence a failure is always transported to a failure.
-/
namespace Transfers.Four

open Eight (Block Cell)

def gain (p : Rise) (t : Nat) (a : Cell) : Row 8 :=
  fun i => if i = 0 then p.sum+t-delta p a else if i = a then delta p a else 0

def lift (p : Rise) (t : Nat) (a : Cell) (x : Row 8) := add x (gain p t a)

theorem lift_agree {x y : Row 8} {Q : Block} (p : Rise) (t : Nat) (a : Cell)
    (h : Agree Q x y) : Agree Q (lift p t a x) (lift p t a y) := by
  intro i hi
  simp only [lift,add,h i hi]

private theorem gain_sum (p : Rise) (t : Nat) (a : Cell) :
    total (gain p t a) = p.sum+t := by
  have le : delta p a ≤ p.sum := by
    rw [← delta_sum p]
    exact Batch.cell_le_mass _ (List.mem_finRange a)
  have none : delta p 0 = 0 := rfl
  rw [total8]
  rcases cases8 a with h|h|h|h|h|h|h|h <;> subst a <;> simp [gain,none] <;> omega

private theorem fit (p : Rise) (t k z : Nat) (a i : Cell) :
    cap zero 0 z i + gain p t a i ≤ cap p t (z+k) i := by
  have change : cap p t (z+k) i = cap zero 0 z i +
      (if i = 0 then p.sum+t+k else delta p i) := by
    rcases cases8 i with h|h|h|h|h|h|h|h <;> subst i
    · change 15+p.sum+t+(z+k) = 15+0+0+z+(p.sum+t+k)
      omega
    all_goals rfl
  rw [change]
  unfold gain
  split
  · omega
  split
  · rename_i eq
    rw [eq]
    exact Nat.le_refl _
  · omega

theorem lift_ok {x : Row 8} {z : Nat} (p : Rise) (t k : Nat) (a : Cell)
    (ok : OK zero 0 z x) : OK p t (z+k) (lift p t a x) := by
  constructor
  · intro i
    exact Nat.le_trans (Nat.add_le_add_right (ok.1 i) _) (fit p t k z a i)
  · have mass : total (lift p t a x) = total x + total (gain p t a) :=
      add_sum _ _ _
    rw [mass,gain_sum]
    have : total x = 17 := ok.2
    omega

private theorem cap_sum (p : Rise) (t z : Nat) :
    total (cap p t z) = 39+2*p.sum+t+z := by
  rw [total8]
  change 15+p.sum+t+z+(8+p.b)+(6+p.c)+(4+p.d)+2+2+1+1 = _
  unfold Rise.sum
  omega

private theorem other_sum {x : Row 8} {p : Rise} {t z : Nat} (ok : OK p t z x) :
    total (other (cap p t z) x) = 22+p.sum+z := by
  have sum : total x + total (other (cap p t z) x) = total (cap p t z) :=
    mass_other_sum (fun i _ => ok.1 i)
  rw [ok.2,cap_sum] at sum
  omega

private theorem back {x y : Row 8} {u v : Int}
    (mono : ∀ i, x i ≤ y i) (eq : (total y : Int) + u = total x + v)
    (yes : AboveN y 3 v) : AboveN x 3 u := by
  let d : Row 8 := fun i => y i - x i
  have addy : y = add x d := by
    funext i
    have := mono i
    unfold add d
    omega
  have amount : total y = total x + total d := by rw [addy]; exact add_sum _ _ _
  obtain ⟨L,nd,len,above⟩ := yes
  rw [addy,add_sum] at above
  have bound := Batch.subtotal_le nd d
  exact ⟨L,nd,len,by omega⟩

theorem fail {x : Row 8} {z : Nat} (p : Rise) (t k : Nat) (a : Cell)
    (ok : OK zero 0 z x) (no : test zero 0 z x = false) :
    result p t (z+k) (lift p t a x) = false := by
  have newer := lift_ok p t k a ok
  cases yes : result p t (z+k) (lift p t a x) with
  | false => rfl
  | true =>
    have pass : result zero 0 z x = true := by
      rw [result,voteN_true] at yes ⊢
      refine ⟨back ?_ ?_ yes.1,back ?_ ?_ yes.2⟩
      · intro i
        exact Nat.le_add_right _ _
      · rw [newer.2,ok.2]
        change ((17+p.sum+t : Nat) : Int) + (16+0+0) = (17 : Int)+(16+p.sum+t)
        omega
      · intro i
        have := fit p t k z a i
        unfold other lift add
        omega
      · rw [other_sum newer,other_sum ok]
        have h : zero.sum = 0 := rfl
        omega
    rw [result_eq ok,no] at pass
    contradiction

#print axioms fail

end Transfers.Four
