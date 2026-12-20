import TriHoldBack
import TriPlayLast

/-!
# The observations in the enlarged pool

Apart from a reserved column and the marked donor, the answers already
given form a prefix of the ordinary reply list.
-/

namespace Transfers.Triple

variable {m R d t : Nat} {c x y z w α : Row m} {u v : Int}
  {E L A W G M Q : List (Fin m)} {p i j a b h k l : Fin m}
variable {B C U D V X Y : List (Fin m)} {g f : Fin m}
variable {P F : List (Fin m)} {S T : List Nat} {q : Nat} {r : Row m}

def chargeIf (i : Fin m) (Q : List (Fin m)) := if i ∈ Q then [i] else []

@[simp] theorem mem_chargeIf : k ∈ chargeIf i Q ↔ k = i ∧ i ∈ Q := by
  by_cases h : i ∈ Q <;> simp [chargeIf,h]

theorem prepend (nd : P.Nodup) (hi : i ∉ P) :
    (chargeIf i Q ++ P).Nodup := by
  by_cases h : i ∈ Q <;> simp [chargeIf,h,hi,nd]

theorem Trace.paid (tr : Trace Q (M.erase h) P F)
    (nd : (j :: M).Nodup) (hm : h ∈ M) (qn : Q.Nodup) (sub : Q ⊆ j :: M) :
    (chargeIf j Q ++ (chargeIf h Q ++ P)).Perm Q := by
  obtain ⟨jm,md⟩ := List.nodup_cons.mp nd
  have pn := (List.nodup_append.mp (tr.perm.symm.nodup (md.erase h))).1
  have hp : h ∉ P := fun e => md.not_mem_erase (tr.inside e)
  have jp : j ∉ P := fun e => jm (List.mem_of_mem_erase (tr.inside e))
  have jh : j ≠ h := fun e => jm (e ▸ hm)
  have clean := prepend (Q := Q) (prepend (Q := Q) pn hp) (i := j) (by simp [jh,jp])
  apply (List.perm_ext_iff_of_nodup clean qn).mpr
  intro i
  simp only [List.mem_append,mem_chargeIf]
  constructor
  · rintro (⟨rfl,e⟩ | ⟨rfl,e⟩ | hi)
    · exact e
    · exact e
    · exact tr.asked hi
  · intro hi
    by_cases ij : i = j
    · exact .inl ⟨ij,ij ▸ hi⟩
    by_cases ih : i = h
    · exact .inr (.inl ⟨ih,ih ▸ hi⟩)
    exact .inr (.inr (tr.known hi ((List.mem_erase_of_ne ih).mpr
      ((List.mem_cons.mp (sub hi)).resolve_left ij))))

theorem perm_prefix (front : (T ++ S).Perm (P.map r)) (low : ∀ n ∈ S, n ≤ t)
    (extra : ∀ n ∈ F.map r, n ≤ t) :
    ∃ L, ((F ++ P).map r).Perm (T ++ L) ∧ ∀ n ∈ L, n ≤ t := by
  rw [List.map_append]
  refine ⟨S ++ F.map r,?_,fun n hn => (List.mem_append.mp hn).elim (low n) (extra n)⟩
  rw [← List.append_assoc]
  exact List.perm_append_comm.trans (front.symm.append_right _)

theorem insert_prefix {L : List Nat} (front : (P.map r).Perm (T ++ S))
    (low : ∀ n ∈ S, n ≤ t) (extra : ∀ n ∈ L, n ≤ t)
    (perm : (Q.map x).Perm (L ++ P.map r)) :
    ∃ A, (Q.map x).Perm (T ++ A) ∧ ∀ n ∈ A, n ≤ t := by
  refine ⟨S ++ L,?_,fun n hn => (List.mem_append.mp hn).elim (low n) (extra n)⟩
  rw [← List.append_assoc]
  exact perm.trans (List.perm_append_comm.trans (front.append_right _))

/-- If two different special columns are still hidden, they are exactly
    the two positions left free. -/
theorem last_special (o : Options M a b) (perm : (g :: f :: Q).Perm (j :: M))
    (na : a ∉ Q) (nb : b ∉ Q) :
    (g = a ∨ g = b) ∧ (f = a ∨ f = b) := by
  have ma : a = g ∨ a = f := by
    simpa only [List.mem_cons,na,or_false] using
      perm.mem_iff.mpr (List.mem_cons_of_mem j o.left)
  have mb : b = g ∨ b = f := by
    simpa only [List.mem_cons,nb,or_false] using
      perm.mem_iff.mpr (List.mem_cons_of_mem j o.right)
  have := o.ne
  rcases ma with rfl | rfl <;> rcases mb with rfl | rfl <;> simp_all

#print axioms Trace.paid

end Transfers.Triple
