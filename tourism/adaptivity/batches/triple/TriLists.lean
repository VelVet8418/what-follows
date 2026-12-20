import TriFrame

/-!
# Removing blocks and summing rows
-/

namespace Transfers.Triple

variable {m R d t : Nat} {c x y z w α : Row m} {u v : Int}
  {E L A W G M Q : List (Fin m)} {p i j a b h : Fin m}

variable {U V B C : List (Fin m)}

def rest (E U : List (Fin m)) := E.filter (fun i => decide (i ∉ U))

@[simp] theorem mem_rest : i ∈ rest E U ↔ i ∈ E ∧ i ∉ U := by simp [rest]

theorem rest_nd (nd : E.Nodup) (U : List (Fin m)) : (rest E U).Nodup :=
  List.filter_sublist.nodup nd

theorem append_nd (na : A.Nodup) (nb : B.Nodup) (sep : ∀ i ∈ A, i ∉ B) :
    (A ++ B).Nodup :=
  List.nodup_append.mpr ⟨na, nb, fun i hi _ hj e => sep i hi (e ▸ hj)⟩

theorem apart (nd : (A ++ B).Nodup) (hi : i ∈ A) : i ∉ B :=
  fun h => (List.nodup_append.mp nd).2.2 i hi i h rfl

theorem detached (nd : E.Nodup) (nu : U.Nodup) (sub : U ⊆ E) :
    (U ++ rest E U).Perm E := by
  have clean := append_nd nu (rest_nd nd U)
    (fun _ h k => (mem_rest.mp k).2 h)
  apply (List.perm_ext_iff_of_nodup clean nd).mpr
  intro i
  by_cases h : i ∈ U
  · simp [h, sub h]
  · simp [h]

theorem rest_len (nd : E.Nodup) (nu : U.Nodup) (sub : U ⊆ E) :
    U.length + (rest E U).length = E.length := by
  simpa only [List.length_append] using (detached nd nu sub).length_eq

theorem perm_subset (na : A.Nodup) (nb : B.Nodup) (sub : A ⊆ B)
    (len : A.length = B.length) : A.Perm B := by
  have e : rest B A = [] := List.length_eq_zero_iff.mp (by
    have := rest_len nb na sub
    omega)
  simpa only [e, List.append_nil] using detached nb na sub

theorem block_sum (nd : E.Nodup) (nu : U.Nodup) (sub : U ⊆ E) (x : Row m) :
    (E.map x).sum = (U.map x).sum + ((rest E U).map x).sum := by
  rw [← ((detached nd nu sub).map x).sum_nat, List.map_append, List.sum_append]

theorem block_le (nd : E.Nodup) (nu : U.Nodup) (sub : U ⊆ E) (x : Row m) :
    (U.map x).sum ≤ (E.map x).sum := by
  rw [block_sum nd nu sub]
  omega

theorem sum_const (x : Row m) (h : ∀ k ∈ U, x k = t) :
    (U.map x).sum = U.length * t := by
  rw [List.map_congr_left (g := fun _ => t) h, List.map_const', List.sum_replicate_nat]

theorem zero_sum (h : ∀ k ∈ U, x k = 0) : (U.map x).sum = 0 := by
  rw [sum_const x h, Nat.mul_zero]

theorem singleton_sum (hi : i ∈ U) (nd : U.Nodup)
    (h : ∀ k ∈ U, k ≠ i → x k = 0) : (U.map x).sum = x i := by
  rw [Batch.list_mass x hi, zero_sum (fun k hk => h k (List.mem_of_mem_erase hk)
    (nd.mem_erase_iff.mp hk).1), Nat.add_zero]

theorem swap_sum (hi : i ∈ U) (j : Fin m) (x : Row m) :
    ((j :: U.erase i).map x).sum + x i = (U.map x).sum + x j := by
  rw [List.map_cons, List.sum_cons, Batch.list_mass x hi]
  omega

theorem sum_other (hx : Feasible c R x) (U : List (Fin m)) :
    (U.map x).sum + (U.map (other c x)).sum = (U.map c).sum :=
  mass_other_sum (fun i _ => hx.1 i)

theorem k_exact (vc : v < (↑(W.map c).sum : Int)) :
    (↑(K c v W) : Int) + v + 1 = ↑(W.map c).sum := by
  unfold K
  omega

theorem witness_iff (hx : Feasible c R x) (vc : v < (↑(W.map c).sum : Int)) :
    v < (↑(W.map (other c x)).sum : Int) ↔ (W.map x).sum ≤ K c v W := by
  have := k_exact vc
  have := sum_other hx W
  omega

theorem witness_mass (hx : Feasible c R x) (pass : v < (↑(W.map (other c x)).sum : Int)) :
    (W.map x).sum ≤ K c v W := by
  have := sum_other hx W
  exact (witness_iff hx (by omega)).mp pass

theorem move_sum (nd : U.Nodup) (tr : Transfer i j x y) :
    (U.map x).sum + (if j ∈ U then 1 else 0) =
    (U.map y).sum + (if i ∈ U then 1 else 0) := by
  induction U with
  | nil => simp
  | cons k U ih =>
    obtain ⟨out, nu⟩ := List.nodup_cons.mp nd
    have eq := ih nu
    by_cases ki : k = i
    · subst k
      have := tr.loss
      simp [out, tr.distinct.symm] at eq ⊢
      omega
    by_cases kj : k = j
    · subst k
      have := tr.gain
      simp [out, tr.distinct] at eq ⊢
      omega
    have := tr.off k ki kj
    simp [Ne.symm ki, Ne.symm kj]
    omega

theorem Setup.h_pos (s : Setup c R d u v E p L) (pos : 1 ≤ t) : 1 ≤ H c L t := by
  have := Batch.cell_le_mass (fun i => min (c i) t) (List.getLast_mem s.tail)
  have := s.pos (L.getLast s.tail)
  unfold H
  omega

#print axioms move_sum

end Transfers.Triple
