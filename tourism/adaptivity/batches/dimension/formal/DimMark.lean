import DimPayment

/-!
# A marked column and the final ordinary donor
-/

namespace Transfers.Dimension

variable {m : Nat} {c z x : Row m} {R h k d s n t : Nat} {u v : Int}
  {G B W K C Q D N X T : List (Fin m)} {i j a b : Fin m}
  {L M : List Nat}

def markRule (B : List (Fin m)) (j : Fin m) (n : Nat) : Rule m :=
  fun A i => if i ∈ j :: B then debit B j n A i else 0

theorem mark_at (nb : B.Nodup) (nq : Q.Nodup) (miss : j ∉ B)
    (order : inOrder B Q = D ++ a :: T) :
    ∃ f, (f = j ∨ f = a) ∧
      (f = a → j ∈ Q) ∧ (f = j → j ∈ Q → D.length < (seen B Q).length) ∧
      Charges (markRule B j D.length) Q f := by
  obtain ⟨f,fa,early,late,debit⟩ := debit_at nb nq miss order
  have mem := (inOrder_perm nb nq).subset (show a ∈ inOrder B Q by simp [order])
  have fm : f ∈ j :: B := fa.elim (fun e => by simp [e]) (fun e => by simp [e,mem])
  refine ⟨f,fa,early,late,?_⟩
  intro P k R eq
  by_cases inB : k ∈ j :: B
  · simp only [markRule,ite_eq_left inB]
    exact debit P k R eq inB
  have ne : k ≠ f := fun e => inB (e ▸ fm)
  simp [markRule,inB,ne]

theorem last_value {x : Row m} (eq : N.map x = L ++ [t]) :
    ∃ P a, N = P ++ [a] ∧ P.length = L.length ∧ x a = t := by
  have ne : N.reverse ≠ [] := by
    intro h
    have nn : N = [] := by simpa using h
    rw [nn] at eq
    simp at eq
  obtain ⟨a,P,h⟩ := List.exists_cons_of_ne_nil ne
  have split := congrArg List.reverse h
  rw [List.reverse_reverse,List.reverse_cons] at split
  rw [split] at eq
  have rest : x a = t ∧ P.map x = L.reverse := by simpa using congrArg List.reverse eq
  exact ⟨P.reverse,a,split,by simpa using congrArg List.length rest.2,rest.1⟩

theorem Deal.last_slot (pkt : Deal c z x R h k s u v B K C W Q D N X (L ++ [t]) i j b) :
    ∃ a P, a ∈ N ∧ x a = t ∧ inOrder B Q = P ++ [a,b] ∧ P.length = K.length + L.length := by
  obtain ⟨P,a,split,len,val⟩ := last_value pkt.gn
  have kd : D.length = K.length := by simpa using congrArg List.length pkt.kd
  exact ⟨a,D ++ P,by simp [split],val,by simp [pkt.order,split],by simp [kd,len]⟩

theorem Deal.subset (pkt : Deal c z x R h k s u v B K C W Q D N X L i j b)
    (nb : B.Nodup) (nq : Q.Nodup) : N.Nodup ∧ N ⊆ B := by
  have perm := inOrder_perm nb nq
  rw [pkt.order] at perm
  have nd := perm.nodup_iff.mpr nb
  exact ⟨(List.nodup_append.mp (List.nodup_append.mp nd).1).2.1,
    fun {a} ha => perm.subset (by simp [ha])⟩

theorem two_hidden (nb : B.Nodup) (nq : Q.Nodup) (order : inOrder B Q = D ++ [a,b])
    (unseen : ¬ OneFree B Q) : a ∉ Q ∧ b ∉ Q ∧ (seen B Q).length ≤ D.length := by
  have perm := inOrder_perm nb nq
  rw [order] at perm
  have bm := perm.subset (show b ∈ D ++ [a,b] by simp)
  have sub (ha : a ∈ Q) : B ⊆ b :: Q := by
    intro e he
    rcases List.mem_append.mp (perm.mem_iff.mpr he) with hd | h
    · exact List.mem_cons_of_mem _ (prior_known order ha hd)
    simp at h
    rcases h with rfl | rfl <;> simp [ha]
  have aq : a ∉ Q := fun ha => unseen ⟨b,bm,sub ha⟩
  have bq : b ∉ Q := by
    intro h
    have shape : inOrder B Q = (D ++ [a]) ++ [b] := by simp [order]
    exact aq (prior_known shape h (by simp))
  have sd : seen B Q ⊆ D := by
    intro k hk
    obtain ⟨kq,kb⟩ := mem_seen.mp hk
    have ka : k ≠ a := fun e => aq (e ▸ kq)
    have kn : k ≠ b := fun e => bq (e ▸ kq)
    exact (List.mem_append.mp (perm.mem_iff.mpr kb)).resolve_right (by simp [ka,kn])
  exact ⟨aq,bq,(seen_nd nq).length_le_of_subset sd⟩

/-- Put a positive value last if there is one. -/
theorem donor_order (z : Row m) (G : List (Fin m)) :
    (∀ a ∈ G, z a = 0) ∨ ∃ L t, (L ++ [t]).Perm (G.map z) ∧ 0 < t := by
  by_cases zero : ∀ a ∈ G, z a = 0
  · exact .inl zero
  have ex : ∃ a ∈ G, 0 < z a := by
    apply Classical.byContradiction
    intro none
    exact zero (fun a ha => Nat.eq_zero_of_not_pos fun pos => none ⟨a,ha,pos⟩)
  obtain ⟨a,ha,positive⟩ := ex
  have perm := (List.perm_cons_erase ha).symm.map z
  rw [List.map_cons] at perm
  exact .inr ⟨_,_,List.perm_append_comm.trans perm,positive⟩

end Transfers.Dimension
