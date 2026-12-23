import EightSupports

/-!
# Eight columns with four growing capacities

The central capacities are 8+b, 6+c, 4+d with b ≥ c ≥ d. The two
witnesses, whenever they both use the leading column, need another
19+b+c+d units in the union of their two remaining pairs.
-/
namespace Transfers.Four

open Eight (Block Cell choose chosen)

def row (a b c d e f g h : Nat) : Row 8 :=
  fun i => [a,b,c,d,e,f,g,h][i.val]'i.isLt

structure Rise where
  b : Nat
  c : Nat
  d : Nat
  bc : c ≤ b
  cd : d ≤ c

def zero : Rise := ⟨0,0,0,by decide,by decide⟩
def Rise.sum (p : Rise) := p.b+p.c+p.d
def delta (p : Rise) := row 0 p.b p.c p.d 0 0 0 0
def base := row 15 8 6 4 2 2 1 1
def cap (p : Rise) (t z : Nat) : Row 8 :=
  row (15+p.sum+t+z) (8+p.b) (6+p.c) (4+p.d) 2 2 1 1
def OK (p : Rise) (t z : Nat) (x : Row 8) := Feasible (cap p t z) (17+p.sum+t) x
noncomputable def result (p : Rise) (t z : Nat) :=
  voteN (cap p t z) 3 3 (16+(p.sum:Int)+t) (16+(p.sum:Int)+z)

theorem cases8 (i : Cell) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
  exact (by decide : ∀ i : Cell, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨
    i = 5 ∨ i = 6 ∨ i = 7) i

theorem total8 (x : Row 8) :
    total x = x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 := by
  rw [total, show List.finRange 8 = [0,1,2,3,4,5,6,7] by decide]
  simp
  omega

def add (x y : Row 8) := fun i => x i + y i

theorem add_sum (L : Block) (x y : Row 8) :
    (L.map (add x y)).sum = (L.map x).sum + (L.map y).sum := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp only [List.map_cons,List.sum_cons,add]
    omega

theorem delta_sum (p : Rise) : total (delta p) = p.sum := by
  rw [total8]
  change 0+p.b+p.c+p.d+0+0+0+0 = p.b+p.c+p.d
  omega

theorem small_delta (p : Rise) {L : Block} (nd : L.Nodup) :
    (L.map (delta p)).sum ≤ p.sum := by
  rw [← delta_sum p]
  exact Batch.subtotal_le nd _

def rest (x : Row 8) := x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7

structure Facts (p : Rise) (t z : Nat) (x : Row 8) : Prop where
  all : x 0 + rest x = 17+p.sum+t
  a : x 0 ≤ 15+p.sum+t+z
  b : x 1 ≤ 8+p.b
  c : x 2 ≤ 6+p.c
  d : x 3 ≤ 4+p.d
  e : x 4 ≤ 2
  f : x 5 ≤ 2
  g : x 6 ≤ 1
  h : x 7 ≤ 1

theorem facts {p : Rise} {t z : Nat} {x : Row 8} (ok : OK p t z x) : Facts p t z x := by
  refine ⟨?_,ok.1 0,ok.1 1,ok.1 2,ok.1 3,ok.1 4,ok.1 5,ok.1 6,ok.1 7⟩
  have sum := ok.2
  rw [total,show List.finRange 8 = [0,1,2,3,4,5,6,7] by decide] at sum
  simp at sum
  unfold rest
  omega

def pairs : List Block :=
  [[1,2],[1,3],[1,4],[1,5],[1,6],[1,7],[2,3],[2,4],[2,5],[2,6],[2,7],
   [3,4],[3,5],[3,6],[3,7],[4,5],[4,6],[4,7],[5,6],[5,7],[6,7]]

def large : List (Block × Nat) :=
  [([1,2],13),([1,3],11),([2,3],9),
   ([1,4],9),([1,5],9),([1,6],9),([1,7],9),
   ([2,4],7),([2,5],7),([2,6],7),([2,7],7),
   ([3,4],5),([3,5],5),([3,6],5),([3,7],5)]

def Small (m e f : Nat) : Prop :=
  m ≤ 2 ∨ (m = 3 ∧ (e = 2 ∨ f = 2)) ∨ (m = 4 ∧ e+f = 4)

def Good (p : Rise) (t z : Nat) (x : Row 8) : Prop :=
  17+p.sum+t ≤ x 1 + x 2 + x 3 ∨
  (x 1 + x 2 + x 3 + z ≤ 1 ∧ Small (rest x) (x 4) (x 5)) ∨
  ∃ w ∈ large, w.2 + (w.1.map (delta p)).sum ≤ rest x ∧ rest x ≤ (w.1.map x).sum

private theorem valid : ∀ P ∈ pairs, (0 :: P).Nodup ∧ (0 :: P).length = 3 ∧
    ∀ i ∈ P, i ≠ 0 := by decide +kernel

private theorem types : ∀ I ∈ choose 3 (List.finRange 8),
    I = [1,2,3] ∨ (∃ P ∈ pairs, I = 0 :: P) ∨
      (0 ∉ I ∧ (I.map base).sum ≤ 16) := by decide +kernel

private theorem top {p : Rise} {x : Row 8} {n : Nat}
    (bound : ∀ i, i ≠ 0 → x i ≤ add base (delta p) i) :
    AboveN x 3 (16+(p.sum:Int)+n) ↔
      17+p.sum+n ≤ x 1+x 2+x 3 ∨ ∃ P ∈ pairs, 17+p.sum+n ≤ x 0 + (P.map x).sum := by
  constructor
  · rintro ⟨W,nd,len,hi⟩
    let I := (List.finRange 8).filter fun i => decide (i ∈ W)
    have sub : I.Sublist (List.finRange 8) := List.filter_sublist
    have perm : I.Perm W := by
      rw [List.perm_ext_iff_of_nodup (sub.nodup (List.nodup_finRange _)) nd]
      intro i
      simp [I]
    have mem := chosen sub
    rw [perm.length_eq,len] at mem
    have enough : 17+p.sum+n ≤ (I.map x).sum := by rw [(perm.map x).sum_nat]; omega
    rcases types I mem with eq | ⟨P,hP,eq⟩ | ⟨off,low⟩
    · left
      rw [eq] at enough
      simp at enough
      omega
    · right
      exact ⟨P,hP,by rw [eq] at enough; exact enough⟩
    · have le := mass_sum_le (U := I) (y := add base (delta p)) (x := x)
        (fun i h => bound i fun eq => off (eq ▸ h))
      rw [add_sum] at le
      have := small_delta p (sub.nodup (List.nodup_finRange _))
      omega
  rintro (yes | ⟨P,hP,yes⟩)
  · exact ⟨[1,2,3],by decide,rfl,by simp; omega⟩
  exact ⟨0::P,(valid P hP).1,(valid P hP).2.1,by rw [List.map_cons,List.sum_cons]; omega⟩

private theorem tail_eq (p : Rise) (t z : Nat) (i : Cell) (hi : i ≠ 0) :
    cap p t z i = add base (delta p) i := by
  rcases cases8 i with h|h|h|h|h|h|h|h <;> subst i <;> first | contradiction | rfl

private def outside (P Q : Block) := P.filter fun i => decide (i ∉ Q)

private theorem reduced : ∀ P ∈ pairs, ∀ Q ∈ pairs,
    (outside P Q ++ Q).Nodup ∧
    (19 ≤ ((outside P Q).map base).sum + (Q.map base).sum →
    (P ++ Q).Nodup ∧ ∃ w ∈ large, w.1 = P ∧ w.2 + (Q.map base).sum ≤ 19) := by
  decide +kernel

private theorem partners : ∀ w ∈ large, w.1 ∈ pairs ∧
    ∃ Q ∈ pairs, (0 :: w.1 ++ Q).Nodup ∧ 19 ≤ w.2 + (Q.map base).sum ∧
      [1,2,3] ⊆ w.1 ++ Q := by
  decide +kernel

private theorem pair_value {p : Rise} {t z : Nat} {x : Row 8} {Q : Block}
    (ok : OK p t z x) (mem : Q ∈ pairs) :
    (Q.map x).sum + (Q.map (other (cap p t z) x)).sum = (Q.map base).sum + (Q.map (delta p)).sum := by
  have eq : Q.map (cap p t z) = Q.map (add base (delta p)) := List.map_congr_left
    (fun i hi => tail_eq p t z i ((valid Q mem).2.2 i hi))
  rw [← add_sum Q base (delta p),← eq]
  exact mass_other_sum (fun i _ => ok.1 i)

private theorem main_pairs {p : Rise} {t z : Nat} {x : Row 8} (ok : OK p t z x) :
    ((∃ P ∈ pairs, rest x ≤ (P.map x).sum) ∧
      ∃ Q ∈ pairs, 19+p.sum ≤ rest x + (Q.map (other (cap p t z) x)).sum) ↔
    ∃ w ∈ large, w.2 + (w.1.map (delta p)).sum ≤ rest x ∧ rest x ≤ (w.1.map x).sum := by
  constructor
  · rintro ⟨⟨P,hP,hi⟩,Q,hQ,yes⟩
    have sub : P ⊆ outside P Q ++ Q := by
      intro i h
      by_cases j : i ∈ Q <;> simp [outside,h,j]
    have le := Gap.mass_sub (List.nodup_cons.mp (valid P hP).1).2 sub x
    rw [List.map_append,List.sum_append] at le
    have val := pair_value ok hQ
    have b := mass_sum_le (U := outside P Q) (y := add base (delta p)) (x := x) (by
      intro i h
      rw [← tail_eq p t z i ((valid P hP).2.2 i (List.mem_filter.mp h).1)]
      exact ok.1 i)
    obtain ⟨nd,more⟩ := reduced P hP Q hQ
    have lim := small_delta p nd
    rw [List.map_append,List.sum_append] at lim
    rw [add_sum] at b
    obtain ⟨nd',w,hw,eq,small⟩ := more (by omega)
    have dis := small_delta p nd'
    rw [List.map_append,List.sum_append] at dis
    exact ⟨w,hw,by rw [eq]; omega,by rw [eq]; exact hi⟩
  rintro ⟨w,hw,low,hi⟩
  obtain ⟨hp,Q,hq,nd,val,sub⟩ := partners w hw
  refine ⟨⟨_,hp,hi⟩,Q,hq,?_⟩
  have all := Gap.mass_sub (by decide : ([1,2,3] : Block).Nodup) sub (delta p)
  rw [List.map_append,List.sum_append] at all
  have small : ([1,2,3].map (delta p)).sum = p.sum := by
    change p.b + (p.c + (p.d + 0)) = p.b+p.c+p.d
    omega
  have le := Batch.subtotal_le nd x
  simp only [List.map_cons,List.sum_cons,List.map_append,List.sum_append,ok.2] at le
  have := (facts ok).all
  have := pair_value ok hq
  omega

private theorem small_pairs {p : Rise} {t z : Nat} {x : Row 8} (ok : OK p t z x)
    (low : x 1+x 2+x 3+z ≤ 1) :
    (∃ P ∈ pairs, rest x ≤ (P.map x).sum) ↔ Small (rest x) (x 4) (x 5) := by
  obtain ⟨_,_,_,_,_,he,hf,hg,hh⟩ := facts ok
  unfold Small rest
  simp [pairs]
  constructor
  · intro h
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
  intro h
  rcases h with h | ⟨h,h|h⟩ | h <;> omega

theorem classify {p : Rise} {t z : Nat} {x : Row 8} (ok : OK p t z x) : result p t z x = true ↔ Good p t z x := by
  have h := facts ok
  have xok : ∀ i, i ≠ 0 → x i ≤ add base (delta p) i := fun i hi => by
    rw [← tail_eq p t z i hi]
    exact ok.1 i
  have yok : ∀ i, i ≠ 0 → other (cap p t z) x i ≤ add base (delta p) i := fun i hi => by
    rw [← tail_eq p t z i hi]
    exact Nat.sub_le _ _
  have sx : (∃ P ∈ pairs, 17+p.sum+t ≤ x 0 + (P.map x).sum) ↔ (∃ P ∈ pairs, rest x ≤ (P.map x).sum) := by
    have := h.all
    exact exists_congr fun P => and_congr_right fun _ => by omega
  have sy : (∃ Q ∈ pairs, 17+p.sum+z ≤ other (cap p t z) x 0 + (Q.map (other (cap p t z) x)).sum) ↔
      (∃ Q ∈ pairs, 19+p.sum ≤ rest x + (Q.map (other (cap p t z) x)).sum) := by
    have := h.all
    have := h.a
    exact exists_congr fun Q => and_congr_right fun _ => by
      rw [show other (cap p t z) x 0 = 15+p.sum+t+z-x 0 from rfl]
      omega
  have ly : (17+p.sum+z ≤ other (cap p t z) x 1 + other (cap p t z) x 2 + other (cap p t z) x 3) ↔
      x 1+x 2+x 3+z ≤ 1 := by
    have := h.b
    have := h.c
    have := h.d
    change (17+p.sum+z ≤ 8+p.b-x 1 + (6+p.c-x 2) + (4+p.d-x 3)) ↔ _
    unfold Rise.sum
    have := h.b
    have := h.c
    have := h.d
    omega
  rw [result,voteN_true,PassN,top xok,top yok,sx,sy,ly,Good,← main_pairs ok]
  constructor
  · rintro ⟨high|p,small|q⟩
    · exact .inl high
    · exact .inl high
    · exact .inr (.inl ⟨small,(small_pairs ok small).mp p⟩)
    · exact .inr (.inr ⟨p,q⟩)
  rintro (high|⟨small,p⟩|⟨p,q⟩)
  · refine ⟨.inl high,.inr ⟨[4,5],by decide,?_⟩⟩
    change 19+p.sum ≤ rest x + (2-x 4 + (2-x 5 + 0))
    unfold rest
    omega
  · exact ⟨.inr ((small_pairs ok small).mpr p),.inl small⟩
  exact ⟨.inr p,.inr q⟩

#print axioms classify

end Transfers.Four
