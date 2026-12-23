import ThirdReserve

/-!
# Detecting the third occupied position

Two fixed entries and one mobile entry, all at least two. If every
placement in a list passes, a shallow adaptive tree must query the
two fixed positions and all but at most one of the candidates on
some single path. There is no separation assumption on the peaks.
-/
namespace Transfers.ThirdPosition

variable {m R d k a b w : Nat} {c x : Row m} {v : Int}
variable {E W Q : List (Fin m)} {i j p q : Fin m} {t : Tree m}

def triple (i j : Fin m) (a b w : Nat) (p : Fin m) : Row m :=
  fun l => if l = i then a else if l = j then b else if l = p then w else 0

theorem must_read (solves : t.Solves c R (voteN c 3 k (↑R - 1) v))
    (hx : Feasible c R x) (yes : voteN c 3 k (↑R - 1) v x = true)
    (nd : W.Nodup) (len : W.length = 3) (big : ∀ l ∈ W, 2 ≤ x l)
    (zero : x q = 0) (room : 0 < c q) (hidden : q ∉ t.path x) :
    W ⊆ t.path x := by
  intro l hl
  apply Decidable.byContradiction
  intro miss
  have donor := big l hl
  have hole : q ∉ W := fun h => by have := big q h; omega
  have ne : l ≠ q := fun e => hole (e ▸ hl)
  obtain ⟨z,hz,tr⟩ := Batch.move_unit hx ne (by omega) (by omega : x q < c q)
  have out := unchanged (Batch.transfer_agree tr miss hidden)
  rw [solves x hx,solves z hz,yes] at out
  obtain ⟨⟨U,nu,lu,full⟩,_⟩ := voteN_true.mp out.symm
  have sub : q :: W ⊆ U := by
    intro e he
    apply Decidable.byContradiction
    intro outside
    have small := Gap.outside_zero nu (by have := hz.2; omega : total z ≤ (U.map z).sum) outside
    rcases List.mem_cons.mp he with rfl | mem
    · have := tr.gain; omega
    by_cases eq : e = l
    · subst e; have := tr.loss; omega
    have eq' : e ≠ q := fun h => hole (h ▸ mem)
    have := tr.off e eq eq'
    have := big e mem
    omega
  have := (List.nodup_cons.mpr ⟨hole,nd⟩).length_le_of_subset sub
  rw [List.length_cons,len,lu] at this
  omega

theorem zero_available (len : W.length = 3) (mem : p ∈ W)
    (read : p ∈ Q) (short : Q.length + 3 ≤ m) :
    ∃ l, l ∉ W ∧ l ∉ Q := by
  obtain ⟨l,_,miss⟩ := untouched (Q := W.erase p ++ Q) (List.nodup_finRange m) (by
    rw [List.length_append,List.length_erase_of_mem mem,len,List.length_finRange]; omega)
  rw [List.mem_append,not_or] at miss
  have ne : l ≠ p := fun e => miss.2 (e.symm ▸ read)
  exact ⟨l,fun h => miss.1 ((List.mem_erase_of_ne ne).mpr h),miss.2⟩

structure Test (c : Row m) (R k : Nat) (v : Int) (i j : Fin m)
    (a b w : Nat) (E : List (Fin m)) : Prop where
  pos : ∀ l, 0 < c l
  nd : (i :: j :: E).Nodup
  bigA : 2 ≤ a
  bigB : 2 ≤ b
  bigW : 2 ≤ w
  valid : ∀ p ∈ E, Feasible c R (triple i j a b w p) ∧
    voteN c 3 k (↑R - 1) v (triple i j a b w p) = true

theorem Test.lower (g : Test c R k v i j a b w E)
    (size : 2 ≤ E.length) (short : d+3 ≤ m)
    (tree : AdaptiveAtMost c R (voteN c 3 k (↑R - 1) v) d) :
    (i :: j :: E).length ≤ d+1 := by
  let X := triple i j a b w
  let base : Row m := fun l => if l = i then a else if l = j then b else 0
  have same (p) (_ : p ∈ E) (l) (ne : l ≠ p) : X p l = base l := by
    simp [X,base,triple,ne]
  obtain ⟨t,solves,budget⟩ := tree
  obtain ⟨noI,nd⟩ := List.nodup_cons.mp g.nd
  obtain ⟨noJ,ne⟩ := List.nodup_cons.mp nd
  obtain ⟨p,hp,q,hq,pq,_,rule⟩ := reserve X base same t (two_free ne size)
  simp only [List.nil_append] at rule
  have ij : i ≠ j := fun eq => noI (by simp [eq])
  have ip : i ≠ p := fun eq => noI (by simp [eq,hp])
  have jp : j ≠ p := fun eq => noJ (eq.symm ▸ hp)
  have shape : [i,j,p].Nodup := by simp [ij,ip,jp]
  have heavy (l) (hl : l ∈ [i,j,p]) : 2 ≤ X p l := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl
    · simpa [X,triple] using g.bigA
    · simpa [X,triple,ij.symm] using g.bigB
    · simpa [X,triple,ip.symm,jp.symm] using g.bigW
  have off (l) (hl : l ∉ [i,j,p]) : X p l = 0 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hl
    simp [X,triple,hl.1,hl.2.1,hl.2.2]
  obtain ⟨hx,yes⟩ := g.valid p hp
  have len : (t.path (X p)).length ≤ d := budget _ hx
  have need (l) (hole : l ∉ [i,j,p]) (miss : l ∉ t.path (X p)) :
      [i,j,p] ⊆ t.path (X p) :=
    must_read solves hx yes shape rfl heavy (off _ hole) (g.pos _) miss
  rcases rule with ⟨miss,away⟩ | ⟨read,all⟩
  · have qi : q ≠ i := fun eq => noI (by simp [← eq,hq])
    have qj : q ≠ j := fun eq => noJ (eq ▸ hq)
    exact False.elim (miss (need q (by simp [qi,qj,pq.symm]) away (by simp)))
  obtain ⟨l,hole,miss⟩ := zero_available (W := [i,j,p]) rfl (by simp : p ∈ [i,j,p]) read (by omega)
  have sub := need l hole miss
  have cover : i :: j :: E ⊆ q :: t.path (X p) := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | mem
    · exact List.mem_cons_of_mem _ (sub (by simp))
    rcases List.mem_cons.mp mem with rfl | mem
    · exact List.mem_cons_of_mem _ (sub (by simp))
    exact all mem
  have := g.nd.length_le_of_subset cover
  rw [List.length_cons] at this
  simp only [List.length_cons] at this ⊢
  omega

#print axioms must_read
#print axioms Test.lower

end Transfers.ThirdPosition
