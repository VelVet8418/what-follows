import TriTop

/-!
# A common level for all normal configurations in a fixed row naming

The two companions in the first five can absorb the new residual sum.
Any split between the new lower bounds and the two capacities is feasible.
-/

namespace Transfers.Triple.Sync

variable {m R d t q k : Nat} {c z x y w r α : Row m} {u v : Int}
  {E L A B C D W M Y U V G F Q P X : List (Fin m)} {p i j a b g h : Fin m} {S : List Nat}
variable {l : Nat}

def level (c : Row m) (p : Fin m) (u : Int) := min (c p - 1) (u.toNat / 3)

structure Pair (c : Row m) (R : Nat) (u v : Int) (E : List (Fin m)) (p : Fin m)
    (L D W : List (Fin m)) (l q : Nat) : Prop where
  nd : D.Nodup
  len : D.length = 2
  room : ∀ i ∈ D, l + 1 ≤ c i
  low : 2 * l ≤ q
  high : q ≤ (D.map c).sum
  realize : ∀ {γ : Row m}, (D.map γ).sum = q → (∀ i ∈ D, l ≤ γ i ∧ γ i ≤ c i) →
    Normal c R u v E p L D W γ l

theorem prepare (s : Setup c R d u v E p L) (up : Upper c R d u v E p L)
    (n : Normal c R u v E p L A W α t) :
    ∃ D, (D ++ W).Perm (E.take 5) ∧
      Pair c R u v E p L D W (level c p u) (u.toNat - level c p u) := by
  obtain ⟨D, perm, dom⟩ := top_pair s up n
  have nd := perm.symm.nodup ((List.take_sublist 5 E).nodup s.nd)
  have len : D.length = 2 := by
    have h := perm.length_eq
    rw [List.length_append, n.lw, List.length_take_of_le s.five] at h
    omega
  have de : D ⊆ E := fun {_} hi =>
    (List.take_sublist 5 E).subset (perm.subset (List.mem_append_left _ hi))
  have lower := mass_sum_le (U := A) (x := fun _ => t) (y := α) n.order
  rw [List.map_const', List.sum_replicate_nat, n.la] at lower
  have fit := mass_sum_le (U := A) (x := α) (y := c) n.fit
  have cap := n.cap
  have room := n.room
  let l := level c p u
  have old : t ≤ l := by unfold l level; omega
  have pos := Nat.le_trans n.pos old
  have bound : l + 1 ≤ c p := by unfold l level; omega
  have low : 2 * l ≤ u.toNat - l := by unfold l level; omega
  refine ⟨D,perm,(List.nodup_append.mp nd).1,len,
    fun i hi => Nat.le_trans bound (s.high i (de hi)),low,by omega,?_⟩
  intro γ sum limits
  have shape : Shape c u E p D W γ l :=
    ⟨(List.nodup_append.mp nd).1,n.wd,len,n.lw,de,n.we,fun _ hi => apart nd hi,
      pos,fun i hi => (limits i hi).1,by omega,fun i hi => (limits i hi).2,bound⟩
  refine shape.normal s ?_ n.v_lt ?_
  · have := n.j_eq s
    omega
  · have := j_le_k s up n
    have := up.k_le_t n
    have := s.h_pos pos
    omega

#print axioms prepare

end Transfers.Triple.Sync
