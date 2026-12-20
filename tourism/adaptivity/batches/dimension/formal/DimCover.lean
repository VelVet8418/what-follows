import DimMark

/-!
# Saturated covers and their complements
-/

namespace Transfers.Dimension

variable {m : Nat} {c z w : Row m} {R h k d s : Nat} {u v : Int}
  {E A H G U W K C Y Z B Q : List (Fin m)} {i j : Fin m}

theorem same_size {L K : List (Fin m)} (nd : L.Nodup)
    (sub : L ⊆ K) (len : L.length = K.length) : L.Perm K := by
  induction L generalizing K with
  | nil =>
    have e := List.length_eq_zero_iff.mp len.symm
    rw [e]
  | cons a L ih =>
    have ha := sub List.mem_cons_self
    obtain ⟨miss, nd'⟩ := List.nodup_cons.mp nd
    have rest : L ⊆ K.erase a := by
      intro k hk
      have ka : k ≠ a := fun e => miss (e ▸ hk)
      exact (List.mem_erase_of_ne ka).mpr (sub (List.mem_cons_of_mem a hk))
    have len' : L.length = (K.erase a).length := by
      rw [List.length_erase_of_mem ha, ← len, List.length_cons, Nat.add_sub_cancel]
    exact ((ih nd' rest len').cons a).trans (List.perm_cons_erase ha).symm

theorem tight_cover (parts : Parts E A H G U W) (nd : E.Nodup)
    (len : G.length + U.length + H.length ≤ E.length) : H ⊆ E := by
  have sub : E ⊆ G ++ U ++ H := by
    intro t ht
    by_cases ah : t ∈ A <;> by_cases hh : t ∈ H <;>
      simp [parts.g, parts.u, ht, ah, hh]
  have := parts.cover nd
  have eq := same_size nd sub (by rw [List.length_append,List.length_append]; omega)
  exact fun {_} ha => eq.symm.subset (List.mem_append.mpr (.inr ha))

theorem Solo.full_A_of_short (sh : Solo c z w R h k d u v E i j A s Y Z G U W)
    (short : d < h) (eq : G.length + W.length = d) :
    A ⊆ E ∧ d ≤ A.length := by
  have := sh.st.count
  have := sh.st.jump.len
  have := sh.parts.swap.cover sh.st.frame.nd
  exact ⟨tight_cover sh.parts.swap sh.st.frame.nd (by omega),by omega⟩

theorem Solo.full_A (sh : Solo c z w R h k d u v E i j A s Y Z G U W)
    (lim : Limit c R h k d u v) (eq : G.length + W.length = d) :
    A ⊆ E ∧ d ≤ A.length :=
  sh.full_A_of_short (lim.short sh.st.frame).1 eq

theorem oneFree_of_all (ha : i ∈ B) (all : B ⊆ Q) : OneFree B Q :=
  ⟨i,ha,fun {_} h => List.mem_cons_of_mem _ (all h)⟩

theorem seen_full (nq : Q.Nodup)
    (size : B.length ≤ (seen B Q).length) : B ⊆ Q := by
  have sub : seen B Q ⊆ B := fun {_} ha => (mem_seen.mp ha).2
  have le := (seen_nd nq).length_le_of_subset sub
  have perm := same_size (seen_nd nq) sub (Nat.le_antisymm le size)
  exact fun {_} ha => (mem_seen.mp (perm.symm.subset ha)).1

theorem all_but_one (nb : B.Nodup) (nw : W.Nodup) (sep : ∀ a ∈ W, a ∉ B)
    (size : d + 1 ≤ B.length + W.length) (bound : Q.length ≤ d)
    (all : B ⊆ Q) (one : OneFree W Q) :
    d + 1 = B.length + W.length ∧ Q ⊆ B ++ W := by
  obtain ⟨a,_,sub⟩ := one
  have nd : (B ++ W).Nodup := List.nodup_append.mpr
    ⟨nb,nw,fun i hi j hj e => sep j hj (e ▸ hi)⟩
  have smaller : B ++ W ⊆ a :: Q := by
    intro t ht
    exact (List.mem_append.mp ht).elim (fun h => List.mem_cons_of_mem _ (all h)) (fun h => sub h)
  have eq := nd.length_le_of_subset smaller
  rw [List.length_append,List.length_cons] at eq
  have perm := same_size nd smaller (by rw [List.length_append,List.length_cons]; omega)
  exact ⟨by omega,fun {_} h => perm.symm.subset (List.mem_cons_of_mem _ h)⟩

end Transfers.Dimension
