import TriDuel

/-!
# Uniqueness after fixing large companions

Both proofs excluding a one-column replacement also allow the new
column to be p. This gives the boundary capacity gap in all sizes.
-/

namespace Transfers.Triple

variable {m R d t : Nat} {c x y z w α : Row m} {u v : Int}
  {E L A W G M Q : List (Fin m)} {p i j a b h k l : Fin m}
variable {B C U D V X Y : List (Fin m)} {g f : Fin m}
variable {P F : List (Fin m)} {S T : List Nat} {q : Nat} {r : Row m}

theorem Alternative.exclude (o : Alternative c R d u v E L W C t p a b)
    (n : Normal c R u v E p L A W α t) (s : Setup c R d u v E p L)
    (roles : Roles A α t B C) : False := by
  rcases Nat.eq_or_lt_of_le s.three with small | long
  · exact o.short_impossible n s roles small.symm
  · exact o.impossible n s roles long

theorem upper (s : Setup c R d u v E p L) : Upper c R d u v E p L := by
  refine ⟨fun n => n.k_le_t s,?_⟩
  intro A W α t Y n yd ly ye no big
  apply Classical.byContradiction
  intro diff
  obtain ⟨β,B,C,normal,roles,large⟩ := n.balance s
  obtain ⟨a,aw,b,by',bw,cap⟩ := adjacent n.wd n.lw yd ly diff c
  have alt : Alternative c R d u v E L W C t p a b :=
    ⟨aw,List.mem_cons_of_mem _ (ye by'),bw,fun h => no b (roles.ca h) (large b h) by',
      by have := n.eligible s; omega⟩
  exact alt.exclude normal s roles

theorem gap_p (s : Setup c R d u v E p L) (n : Normal c R u v E p L A W α t)
    (i : Fin m) (hi : i ∈ W) : c p + K c v W < c i + reserve c R d u L t := by
  apply Nat.lt_of_not_ge
  intro bad
  obtain ⟨β,B,C,normal,roles,_⟩ := n.balance s
  have alt : Alternative c R d u v E L W C t p i p := by
    refine ⟨hi,List.mem_cons_self,n.pw s,fun h => n.pa s (roles.ca h),?_⟩
    have := swap_sum hi p c
    have := n.k_eq
    omega
  exact alt.exclude normal s roles

#print axioms upper
#print axioms gap_p

end Transfers.Triple
