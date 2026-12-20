import TriDecide
import TriSync

/-!
# A common omitted column for both row namings

For each naming, mark three columns among the first five. If the naming
has no normal configuration, all choices are valid. Two such sets of
marks necessarily intersect.
-/

namespace Transfers.Triple.Selection

variable {m R d : Nat} {c : Row m} {u v : Int}
  {E L : List (Fin m)} {p : Fin m}

def Chosen (c : Row m) (R : Nat) (u v : Int) (E : List (Fin m)) (p : Fin m)
    (L : List (Fin m)) (b : Fin m) : Prop :=
  ∀ {A W α t}, Normal c R u v E p L A W α t → b ∈ W

private theorem mark (s : Setup c R d u v E p L) (laws : Laws c R d u v E p L) :
    ∃ W : List (Fin m), W.Nodup ∧ W.length = 3 ∧ W ⊆ E.take 5 ∧
      ∀ b ∈ W, Chosen c R u v E p L b := by
  by_cases active : ∃ A W α t, Normal c R u v E p L A W α t
  · obtain ⟨A,W,α,t,n⟩ := active
    refine ⟨W,n.wd,n.lw,first_five s laws.toUpper n,?_⟩
    intro b hb _ _ _ _ second
    exact (laws.common n second).mem_iff.mpr hb
  have len := List.length_take_of_le s.five
  refine ⟨(E.take 5).take 3, (List.take_sublist ..).nodup ((List.take_sublist ..).nodup s.nd),
    List.length_take_of_le (by omega), (List.take_sublist ..).subset, ?_⟩
  intro _ _ A W α t n
  exact False.elim (active ⟨A,W,α,t,n⟩)

theorem column (s : Setup c R d u v E p L) (rev : Setup c (total c - R) d v u E p L)
    (laws : Laws c R d u v E p L) (back : Laws c (total c - R) d v u E p L) :
    ∃ b ∈ E.take 5, Chosen c R u v E p L b ∧ Chosen c (total c - R) v u E p L b := by
  obtain ⟨W, nd, len, sub, first⟩ := mark s laws
  obtain ⟨Y, nd', len', sub', second⟩ := mark rev back
  apply Classical.byContradiction
  intro none
  have disj (b) (hb : b ∈ W) : b ∉ Y := fun hy =>
    none ⟨b, sub hb, first b hb, second b hy⟩
  have inc : W ++ Y ⊆ E.take 5 := fun {_} h =>
    (List.mem_append.mp h).elim (fun k => sub k) (fun k => sub' k)
  have size := (append_nd nd nd' disj).length_le_of_subset inc
  rw [List.length_append, len, len', List.length_take_of_le s.five] at size
  omega

#print axioms column

end Transfers.Triple.Selection
