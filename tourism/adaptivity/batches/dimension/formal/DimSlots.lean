import DimReply

/-!
# Reserving the last one or two values of an ordered list
-/

namespace Transfers.Dimension

variable {m : Nat} {B T Q A C H : List (Fin m)} {L : List Nat}
variable {r z : Row m} {a b i : Fin m} {v : Nat}

theorem last_order {B Q : List (Fin m)} (nb : B.Nodup) (nq : Q.Nodup)
    (ne : 0 < B.length) :
    ∃ a T, inOrder B Q = T ++ [a] ∧ (a :: T).Perm B ∧ (a ∈ Q → B ⊆ Q) := by
  have p := inOrder_perm nb nq
  have n : (inOrder B Q).reverse ≠ [] := by
    intro e
    have := congrArg List.length e
    rw [List.length_reverse, p.length_eq, List.length_nil] at this
    omega
  obtain ⟨a,L,h⟩ := List.exists_cons_of_ne_nil n
  have order := congrArg List.reverse h
  rw [List.reverse_reverse,List.reverse_cons] at order
  rw [order] at p
  refine ⟨a,L.reverse,order,List.perm_append_comm.trans p,?_⟩
  intro ha i hi
  rcases List.mem_append.mp (p.mem_iff.mpr hi) with mem | mem
  · exact prior_known order ha mem
  · exact (List.mem_singleton.mp mem).symm ▸ ha

theorem supply_last (z : Row m) (nb : B.Nodup) (nq : Q.Nodup)
    (len : B.length = L.length + 1) (v : Nat) :
    ∃ a T x, (a :: T).Perm B ∧ Supplies B Q (L ++ [v]) x ∧
      T.map x = L ∧ x a = v ∧ (a ∈ Q → B ⊆ Q) ∧ ∀ i, i ∉ B → x i = z i := by
  obtain ⟨a,T,h,p,last⟩ := last_order nb nq (by omega)
  obtain ⟨x,hs,_,off⟩ := supply (L := L ++ [v]) z nb nq (by simp [len])
  have facts : x a = v ∧ T.map x = L := by
    have eq : (T ++ [a]).map x = L ++ [v] := h ▸ (show (inOrder B Q).map x = _ from hs)
    simpa using congrArg List.reverse eq
  exact ⟨a,T,x,p,hs,facts.2,facts.1,last,off⟩

theorem same_prefix {U V : List (Fin m)}
    (nd : (A ++ i :: C).Nodup) (eq : A ++ i :: C = U ++ i :: V) : A = U := by
  have unique {X Y Z : List (Fin m)} (hx : (X ++ i :: Y).Nodup)
      (he : i :: Y = Z ++ i :: V) : Z = [] := by
    cases Z with
    | nil => rfl
    | cons a Z =>
      simp only [List.cons_append,List.cons.injEq] at he
      have miss := (List.nodup_cons.mp (List.nodup_append.mp hx).2.1).1
      exact False.elim (miss (by simp [he.2]))
  rcases List.append_eq_append_iff.mp eq with ⟨Z,h,e⟩ | ⟨Z,h,e⟩
  · rw [unique nd e,List.append_nil] at h
    exact h.symm
  · have nd' := eq ▸ nd
    cases Z with
    | nil => simpa using h
    | cons a Z =>
      simp only [List.cons_append,List.cons.injEq] at e
      have miss := (List.nodup_cons.mp (List.nodup_append.mp nd').2.1).1
      exact False.elim (miss (by simp [e.2]))

/-- The prefix is assigned, while the two ordered terminal positions
are left for a rule that may compare their capacities. -/
structure Slots (B Q : List (Fin m)) (L : List Nat) (z r : Row m)
    (a b : Fin m) (T : List (Fin m)) : Prop where
  perm : (a :: b :: T).Perm B
  nd : B.Nodup
  order : inOrder B Q = T ++ [a,b]
  vals : T.map r = L
  off : ∀ i, i ∉ B → r i = z i

theorem slots (z : Row m) (nb : B.Nodup) (nq : Q.Nodup)
    (len : B.length = L.length + 2) : ∃ a b T r, Slots B Q L z r a b T := by
  have p := inOrder_perm nb nq
  let T := (inOrder B Q).take L.length
  have two : ((inOrder B Q).drop L.length).length = 2 := by
    rw [List.length_drop,p.length_eq,len]
    omega
  obtain ⟨a,U,h⟩ := List.exists_cons_of_ne_nil
    (show (inOrder B Q).drop L.length ≠ [] by intro e; simp [e] at two)
  rw [h,List.length_cons] at two
  obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (show U.length = 1 by omega)
  have order : inOrder B Q = T ++ [a,b] := by
    rw [← h]
    exact (List.take_append_drop _ _).symm
  rw [order] at p
  have perm : (a :: b :: T).Perm B := List.perm_append_comm.trans p
  obtain ⟨r,hs,_,off⟩ := supply (L := L ++ [0,0]) z nb nq (by simp [len])
  unfold Supplies at hs
  rw [order,List.map_append,List.map_cons,List.map_singleton] at hs
  have eq := congrArg List.reverse hs
  simp at eq
  exact ⟨a,b,T,r,perm,nb,order,eq.2.2,off⟩

namespace Slots

variable (sl : Slots B Q L z r a b T)
include sl

theorem nodup : (a :: b :: T).Nodup := sl.perm.nodup_iff.mpr sl.nd

theorem first : a ∈ B := sl.perm.subset List.mem_cons_self

theorem second : b ∈ B := sl.perm.subset (List.mem_cons_of_mem _ List.mem_cons_self)

theorem distinct : a ≠ b :=
  fun h => (List.nodup_cons.mp sl.nodup).1 (by simp [h])

theorem rest {k : Fin m} (hk : k ∈ B) (ka : k ≠ a) (kb : k ≠ b) : k ∈ T :=
  (List.mem_cons.mp ((List.mem_cons.mp (sl.perm.mem_iff.mpr hk)).resolve_left ka)).resolve_left kb

theorem first_seen (ha : a ∈ Q) : B ⊆ b :: Q := by
  intro i hi
  rcases List.mem_cons.mp (sl.perm.mem_iff.mpr hi) with rfl | ht
  · exact List.mem_cons_of_mem _ ha
  rcases List.mem_cons.mp ht with rfl | ht
  · exact List.mem_cons_self
  exact List.mem_cons_of_mem _ (prior_known sl.order ha ht)

theorem last_seen (hb : b ∈ Q) : B ⊆ Q := by
  have shape : inOrder B Q = (T ++ [a]) ++ [b] := by simp [sl.order]
  have sub := prior_known shape hb
  intro i hi
  rcases List.mem_cons.mp (sl.perm.mem_iff.mpr hi) with rfl | ht
  · exact sub (by simp)
  rcases List.mem_cons.mp ht with rfl | ht
  · exact hb
  exact sub (by simp [ht])

theorem at_first (e : Q = A ++ a :: C) : seen B A = T := by
  have shape : inOrder B Q = seen B A ++ a :: (seen B C ++ free B Q) := by
    simp [inOrder, seen, e, sl.first]
  apply same_prefix _ (shape.symm.trans sl.order)
  rw [← shape,sl.order]
  exact (List.perm_append_comm.trans sl.perm).nodup_iff.mpr sl.nd

theorem at_last (e : Q = A ++ b :: C) : seen B A = T ++ [a] := by
  have shape : inOrder B Q = seen B A ++ b :: (seen B C ++ free B Q) := by
    simp [inOrder, seen, e, sl.second]
  have order : inOrder B Q = (T ++ [a]) ++ [b] := by simp [sl.order]
  apply same_prefix _ (shape.symm.trans order)
  rw [← shape,sl.order]
  exact (List.perm_append_comm.trans sl.perm).nodup_iff.mpr sl.nd

theorem early (e : Q = A ++ i :: C) (hi : i ∈ T) :
    (seen B A).length < L.length ∧ r i = offer B L A := by
  have inside := sl.perm.subset (List.mem_cons_of_mem a (List.mem_cons_of_mem b hi))
  have shape : inOrder B Q = seen B A ++ i :: (seen B C ++ free B Q) := by
    simp [inOrder, seen, e, inside]
  obtain ⟨U,V,eq⟩ := List.mem_iff_append.mp hi
  have order : inOrder B Q = U ++ i :: (V ++ [a,b]) := by simp [sl.order,eq]
  have nd : (seen B A ++ i :: (seen B C ++ free B Q)).Nodup := by
    rw [← shape,sl.order]
    exact (List.perm_append_comm.trans sl.perm).nodup_iff.mpr sl.nd
  have pre := same_prefix nd (shape.symm.trans order)
  unfold offer
  rw [pre,← sl.vals,eq,List.map_append,List.map_cons]
  constructor
  · simp
  rw [List.getElem?_append_right (by simp),List.length_map,Nat.sub_self]
  rfl

end Slots

end Transfers.Dimension
