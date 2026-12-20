import TriReserveLast
import TriEnlarge

/-!
# Permuting the two movable companions and the boundary role
-/

namespace Transfers.Triple

variable {m R d t : Nat} {c x y z w α : Row m} {u v : Int}
  {E L A W G M Q : List (Fin m)} {p i j h : Fin m}
variable {B C U D V X Y : List (Fin m)} {g f : Fin m}
variable {P F : List (Fin m)} {a b : Nat} {r : Row m}

namespace Shape
variable (n : Shape c u E p A W α t) (s : Setup c R d u v E p L) (roles : Roles A α t B C)
include n s roles

theorem short_clean : (p :: B).Nodup :=
  List.nodup_cons.mpr ⟨fun h => n.pa s (roles.ba h),roles.bn n.ad⟩

theorem short_fixed (hi : i ∈ C) : i ∉ p :: B := by
  intro h
  rcases List.mem_cons.mp h with rfl | h
  · exact n.pa s (roles.ca hi)
  · exact roles.bc h hi

theorem short_w (hi : i ∈ W) : i ∉ p :: B := by
  intro h
  rcases List.mem_cons.mp h with rfl | h
  · exact n.pw s hi
  · exact n.wa hi (roles.ba h)

theorem short_l (hi : i ∈ L) : i ∉ p :: B := by
  intro h
  rcases List.mem_cons.mp h with rfl | h
  · exact s.ml hi
  · exact s.outside hi (n.ae (roles.ba h))

theorem short_fit (hi : i ∈ p :: B) : t + 1 ≤ c i := by
  rcases List.mem_cons.mp hi with rfl | h
  · exact n.room
  · exact Nat.le_trans n.room (s.high _ (n.ae (roles.ba h)))

/-- Reassign B with its multiplicities. The last query carries the
    value that used to be at the boundary p. -/
theorem short_turn {e : Nat} {U : Int} (hz : Feasible c R z) (za : Agree A z α)
    (old : One.Cut z 3 t U (p :: A)) (zp : z p = e) (cap : e ≤ t + 1)
    (game : Replay (p :: B) (B.map α ++ [e]) z Q r) :
    Feasible c R r ∧ ∃ g D, One.Cut r 3 t U (g :: D) ∧ r g = e ∧ g ∈ p :: B ∧
      (g ∈ Q → p :: B ⊆ Q) ∧ C ⊆ D ∧
      (∀ i ∈ D, i ∈ p :: B ∨ i ∈ C) ∧ (∀ i ∈ C, t + 1 < r i) ∧
      (C ≠ [] → ∀ i ∈ D, t + 1 ≤ r i) := by
  have zb : Agree B z α := fun i hi => za i (roles.ba hi)
  have feasible := game.rearrange hz (n.short_clean s roles)
    (by rw [List.map_cons,List.sum_cons,zp,List.map_congr_left zb,Nat.add_comm])
    (by intro i hi
        have h := n.short_fit s roles hi
        refine ⟨Nat.le_trans cap h,?_⟩
        intro a ha
        obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ha
        exact Nat.le_trans (roles.movable k hk) h)
  obtain ⟨g,F,perm,vals,rg,last⟩ := game.last
  have fr : F ⊆ p :: B := fun {_} h => perm.subset (List.mem_cons_of_mem _ h)
  have gr : g ∈ p :: B := perm.subset List.mem_cons_self
  have rc : Agree C r α := fun i hi =>
    (game.written.2 i (n.short_fixed s roles hi)).trans (za i (roles.ca hi))
  have values : ((F ++ C).map r).Perm (A.map α) := by
    rw [List.map_append,vals,List.map_congr_left rc,← List.map_append]
    exact roles.perm.map _
  have inside (i) (hi : i ∈ F ++ C) : i ∈ p :: B ∨ i ∈ C :=
    (List.mem_append.mp hi).imp_left fun h => fr h
  refine ⟨feasible,g,F ++ C,?_,rg,gr,last,fun _ h => List.mem_append_right _ h,
    inside,fun i hi => (rc i hi).symm ▸ roles.large i hi,fun e _ hi => roles.keep_large e values hi⟩
  have nd : (g :: (F ++ C)).Nodup := by
    apply append_nd (perm.symm.nodup (n.short_clean s roles)) (roles.cn n.ad)
    exact fun i hi hc => n.short_fixed s roles hc (perm.subset hi)
  refine ⟨nd,?_,?_,?_,?_⟩
  · have eq := values.length_eq
    rw [List.length_map,List.length_map,n.la] at eq
    rw [List.length_cons,eq]
  · have eq := old.cap
    rw [List.map_cons,List.sum_cons,List.map_congr_left za,zp] at eq
    rw [List.map_cons,List.sum_cons,rg,values.sum_nat]
    exact eq
  · intro i hi
    rcases List.mem_cons.mp hi with rfl | h
    · rw [rg,← zp]
      exact old.high p List.mem_cons_self
    obtain ⟨k,hk,eq⟩ := List.mem_map.mp
      (values.mem_iff.mp (List.mem_map_of_mem (f := r) h))
    rw [← eq]
    exact n.order k hk
  · intro i hi
    have out : i ∉ p :: B := by
      intro h
      rcases List.mem_cons.mp (perm.mem_iff.mpr h) with rfl | hf
      · exact hi List.mem_cons_self
      · exact hi (by simp [hf])
    rw [game.written.2 i out]
    apply old.low
    intro h
    rcases List.mem_cons.mp h with rfl | ha
    · exact out List.mem_cons_self
    rcases roles.split ha with hb | hc
    · exact out (List.mem_cons_of_mem _ hb)
    · exact hi (by simp [hc])

end Shape

#print axioms Shape.short_turn

end Transfers.Triple
