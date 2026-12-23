import EightReplies

/-!
# Extending the nineteen replies to arbitrarily large capacities

In the two directions of growth the first row gains two and one units
per step. The second gains three and two. Each rate depends only on
the old answer at that position. The witnessing triples of each sample
can carry the corresponding growth in full. No failed row can become
a success if increased at those rates.
-/
namespace Transfers.Eight

def gain (x : Row 8) : Row 8 := fun i =>
  if i.val ≥ 4 ∨ x i ≤ 1 then 0 else if i = 0 ∧ 8 ≤ x i then 2 else 1

def bonus (x : Row 8) : Row 8 := fun i =>
  if i.val < 3 ∧ 4 ≤ x i then 1 else 0

def lift (t z : Nat) (x : Row 8) := stretch t z x (gain x) (bonus x)

private def carries (x g h : Row 8) (n d e : Nat) : Prop :=
  ∃ I ∈ choose 3 (List.finRange 8), I.Nodup ∧ I.length = 3 ∧
    n ≤ (I.map x).sum ∧ d ≤ (I.map g).sum ∧ e ≤ (I.map h).sum

private theorem checked : ∀ x ∈ sample,
    (∀ i ∈ List.finRange 8, x i ≤ base i ∧ gain x i ≤ slope i ∧ bonus x i ≤ extra i) ∧
    total x = 13 ∧ total (gain x) = 2 ∧ total (bonus x) = 1 ∧
    total (other slope (gain x)) = 3 ∧ total (other extra (bonus x)) = 2 ∧
    carries x (gain x) (bonus x) 13 2 1 ∧
    carries (other base x) (other slope (gain x)) (other extra (bonus x)) 19 3 2 := by
  unfold carries
  decide +kernel

theorem small {x : Row 8} (h : x ∈ sample) : OK 0 0 x :=
  ⟨fun i => ((checked x h).1 i (List.mem_finRange i)).1,(checked x h).2.1⟩

private theorem stretched {x g h : Row 8} (t z : Nat) (hx : OK 0 0 x)
    (rate : ∀ i, g i ≤ slope i ∧ h i ≤ extra i)
    (sum : total g = 2) (add : total h = 1) :
    OK t z (stretch t z x g h) ∧ other (cap t z) (stretch t z x g h) =
      stretch t z (other base x) (other slope g) (other extra h) := by
  have baseOK : ∀ i, x i ≤ base i := hx.1
  constructor
  · constructor
    · intro i
      exact Nat.add_le_add (Nat.add_le_add (baseOK i) (Nat.mul_le_mul_right t (rate i).1))
        (Nat.mul_le_mul_right z (rate i).2)
    · have a : total x = 13 := hx.2
      unfold total at a sum add ⊢
      rw [sum_stretch,a,sum,add,Nat.one_mul]
  funext i
  have := baseOK i
  have := Nat.mul_le_mul_right t (rate i).1
  have := Nat.mul_le_mul_right z (rate i).2
  simp only [other,cap,stretch,Nat.sub_mul]
  omega

private theorem grows {x g h : Row 8} {n d e : Nat} (t z : Nat)
    (a : carries x g h (n+1) d e) :
    AboveN (stretch t z x g h) 3 ((n : Int) + d * (t : Int) + e * (z : Int)) := by
  obtain ⟨I,_,nd,len,v,w,p⟩ := a
  have := Nat.mul_le_mul_right t w
  have := Nat.mul_le_mul_right z p
  exact ⟨I,nd,len,by rw [sum_stretch]; omega⟩

theorem accepted {x : Row 8} (t z : Nat) (h : x ∈ sample) :
    OK t z (lift t z x) ∧ result t z (lift t z x) = true := by
  obtain ⟨r,_,sum,add,_,_,a,b⟩ := checked x h
  obtain ⟨hx,eq⟩ := stretched t z (small h)
    (fun i => (r i (List.mem_finRange i)).2) sum add
  refine ⟨hx,?_⟩
  rw [result,voteN_true,PassN,lift,eq]
  have first := grows (n := 12) (d := 2) (e := 1) t z a
  have second := grows (n := 18) (d := 3) (e := 2) t z b
  exact ⟨by simpa using first,second⟩

private theorem back {x g h : Row 8} {n d e t z : Nat} (sum : total g = d)
    (add : total h = e)
    (a : AboveN (stretch t z x g h) 3 ((n : Int) + d * (t : Int) + e * (z : Int))) :
    AboveN x 3 (n : Int) := by
  obtain ⟨I,nd,len,hi⟩ := a
  have b := Batch.subtotal_le nd g
  have c := Batch.subtotal_le nd h
  rw [sum] at b
  rw [add] at c
  have := Nat.mul_le_mul_right t b
  have := Nat.mul_le_mul_right z c
  rw [sum_stretch] at hi
  exact ⟨I,nd,len,by omega⟩

theorem failed {x y : Row 8} (t z : Nat) (h : x ∈ sample) (hy : OK 0 0 y)
    (no : result 0 0 y = false) :
    OK t z (stretch t z y (gain x) (bonus x)) ∧
      result t z (stretch t z y (gain x) (bonus x)) = false := by
  obtain ⟨r,_,sum,add,a,b,_⟩ := checked x h
  obtain ⟨ok,eq⟩ := stretched t z hy (fun i => (r i (List.mem_finRange i)).2) sum add
  refine ⟨ok,?_⟩
  cases he : result t z (stretch t z y (gain x) (bonus x)) with
  | false => rfl
  | true =>
    rw [result,voteN_true,PassN,eq] at he
    have first := back (n := 12) (d := 2) (e := 1) (t := t) (z := z) (x := y) sum add
      (by simpa using he.1)
    have second := back (n := 18) (d := 3) (e := 2) (t := t) (z := z) a b he.2
    have yes : result 0 0 y = true := by
      rw [result,voteN_true]
      have zero : cap 0 0 = base := by funext i; simp [cap,stretch]
      simpa [PassN,zero] using And.intro first second
    rw [yes] at no
    contradiction

theorem lift_agree {x y : Row 8} {Q : Block} (t z : Nat) (h : Agree Q x y) :
    Agree Q (lift t z x) (lift t z y) := by
  intro i hi
  simp only [lift,stretch,gain,bonus,h i hi]

#print axioms accepted
#print axioms failed

end Transfers.Eight
