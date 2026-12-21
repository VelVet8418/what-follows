import GatesCover

/-!
# Two lists chosen from the sum of the two gate entries
-/

namespace Transfers.Gates.Board

open Gap

variable {m : Nat} {s : Board m} {x y : Row m} {i j : Fin m}
variable {X Y Q : List (Fin m)}

/-- The follow-up depends only on the first two answers. -/
def follow (s : Board m) (x : Row m) :=
  if (s.G.map x).sum = 0 then s.B ++ s.tail
  else if (s.G.map x).sum = 3 then s.B ++ s.O
  else s.B ++ s.A

theorem follow_same (h : Agree s.G x y) : s.follow x = s.follow y := by
  unfold follow
  rw [List.map_congr_left h]

theorem follow_len (s : Board m) (x : Row m) :
    s.G.length + (s.follow x).length ≤ s.depth + s.L.length := by
  have := s.lenO
  have := s.large
  have := s.lenA
  unfold follow
  split
  · rw [s.lenG,List.length_append,s.lenB,tail,List.length_append,depth]
    omega
  split <;> rw [s.lenG,List.length_append,s.lenB,depth] <;> omega

theorem outer_follow (hx : s.OK x) (z : s.OuterA x) :
    s.Forces x (s.G ++ s.follow x) := by
  obtain ⟨zero,j,hj,_,mass⟩ := z
  have sum := s.side_sum x
  have gates : (s.G.map x).sum = 0 := by omega
  rw [follow,gates,ite_eq_left rfl]
  intro y hy same
  have p : Agree s.side x y := by
    intro i hi
    apply same
    rcases s.in_side.mp hi with b | g
    · exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl b)))
    exact List.mem_append.mpr (.inl g)
  have t : Agree s.tail x y := fun i h => same i
    (List.mem_append.mpr (.inr (List.mem_append.mpr (.inr h))))
  have ex := s.total_sum x
  have ey := s.total_sum y
  rw [s.core_sum,hx.2,List.map_congr_left p,List.map_congr_left t] at ex
  rw [s.core_sum,hy.2] at ey
  apply passA hy hj
  rw [← t _ hj]
  omega

theorem follow_ok (hx : s.OK x) (yes : s.Yes x) : s.Forces x (s.G ++ s.follow x) := by
  rcases shape hx yes with a | b | z
  · exact outer_follow hx a
  · rw [follow,b.2.1,ite_eq_right (by decide),ite_eq_left rfl]
    apply forceB hx yes b
    · exact side_sub (s := s) (fun _ h => List.mem_append.mpr (.inr (List.mem_append.mpr (.inl h))))
        (fun _ h => List.mem_append.mpr (.inl h))
    exact fun _ h => List.mem_append.mpr (.inr (List.mem_append.mpr (.inr h)))
  have := z.2.1
  rw [follow,ite_eq_right (by omega),ite_eq_right (by omega)]
  apply force_full hx yes s.ndC z.1
  intro i hi
  rcases s.in_core.mp hi with b | a | g
  · exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl b)))
  · exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inr a)))
  exact List.mem_append.mpr (.inl g)

theorem letters (s : Board m) : TwoBatchAtMost s.c s.R s.answer (s.depth + s.L.length) := by
  apply two_batch_iff.mpr
  refine ⟨s.G,fun x _ => ⟨s.follow x,s.follow_len x,?_⟩⟩
  intro y z hy hz ay az same
  have both : Agree (s.G ++ s.follow x) y z := by
    intro i hi
    rcases List.mem_append.mp hi with g | f
    · exact (ay i g).trans (az i g).symm
    exact same _ f
  rw [Bool.eq_iff_iff]
  constructor
  · intro yes
    apply follow_ok hy yes z hz
    rwa [follow_same ay]
  · intro yes
    apply follow_ok hz yes y hy
    rw [follow_same az]
    exact fun i hi => (both i hi).symm

theorem batch_upper (s : Board m) : TwoBatchAtMost s.c s.R s.answer s.price := by
  unfold price
  by_cases h : s.n ≤ s.L.length
  · rw [Nat.min_eq_left h]
    have upper := two_batch_of_sufficient s.fixed_upper
    rw [s.lenActive] at upper
    exact upper
  rw [Nat.min_eq_right (by omega)]
  exact s.letters

#print axioms follow_ok
#print axioms letters
#print axioms batch_upper

end Transfers.Gates.Board
