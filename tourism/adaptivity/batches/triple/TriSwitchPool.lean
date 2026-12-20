import TriSwitch
import TriSync

/-!
# Paying for the common block independently of the first five columns

Reserve the raised value for the last query in the ordinary columns
and p. A zero in that block, a witness zero or a tail zero will
always be available as receiver.
-/

namespace Transfers.Triple.Switch

variable {m R d t : Nat} {c x y z w α : Row m} {u v : Int}
  {E L A W G M Q : List (Fin m)} {p i j a b h k l : Fin m}
variable {B C U D V X Y : List (Fin m)} {g f : Fin m}
variable {P F : List (Fin m)} {S T : List Nat} {q : Nat} {r : Row m}
variable {β : Row m}

def pool (E : List (Fin m)) (p : Fin m) := p :: rest E (E.take 5)

theorem pool_nd (s : Setup c R d u v E p L) : (pool E p).Nodup :=
  List.nodup_cons.mpr ⟨fun h => s.mp (mem_rest.mp h).1,rest_nd s.nd _⟩

theorem pool_len (s : Setup c R d u v E p L) : (pool E p).length + 2 = d := by
  have h := List.take_sublist 5 E
  have cnt := rest_len s.nd (h.nodup s.nd) h.subset
  rw [List.length_take,Nat.min_eq_left s.five,s.len] at cnt
  rw [pool,List.length_cons]
  omega

theorem pool_miss (s : Setup c R d u v E p L) (hi : i ∈ E.take 5) : i ∉ pool E p := by
  intro h
  rcases List.mem_cons.mp h with rfl | h
  · exact s.mp ((List.take_sublist ..).subset hi)
  · exact (mem_rest.mp h).2 hi

theorem pool_outside (s : Setup c R d u v E p L) (hi : i ∈ pool E p) : i ∉ L := by
  rcases List.mem_cons.mp hi with rfl | h
  · exact s.ml
  · exact s.disj (mem_rest.mp h).1

theorem pool_high (s : Setup c R d u v E p L) (hi : i ∈ pool E p) : c p ≤ c i := by
  rcases List.mem_cons.mp hi with rfl | h
  · exact Nat.le_refl _
  · exact s.high i (mem_rest.mp h).1

theorem Match.separate (h : Match A W α B Y β) (diff : ¬ Y.Perm W) : ¬ A ⊆ B := by
  intro sub
  apply diff
  apply perm_subset h.yd h.wd _ h.len
  intro i hi
  have mem := h.same.mem_iff.mpr (List.mem_append_right _ hi)
  exact (List.mem_append.mp mem).resolve_left (fun ha => h.by' i (sub ha) hi)

theorem donor (s : Setup c R d u v E p L) (n : Normal c R u v E p L A W α t)
    (subA : A ⊆ E.take 5) (subB : B ⊆ E.take 5) (diff : ¬ A ⊆ B)
    (side : Side A W α B q Q r) (paid : pool E p ⊆ Q) (short : Q.length ≤ d) :
    ∃ i ∈ A, i ∉ Q := by
  apply Classical.byContradiction
  intro none
  have known : A ⊆ Q := fun {_} hi => Decidable.byContradiction fun e => none ⟨_,hi,e⟩
  rcases side.1 with ⟨k,hq,hb,ha⟩ | tied
  · have sep (i) (hi : i ∈ k :: A) : i ∉ pool E p := by
      rcases List.mem_cons.mp hi with rfl | h
      · exact pool_miss s (subB hb)
      · exact pool_miss s (subA h)
    have clean := append_nd (List.nodup_cons.mpr ⟨ha,n.ad⟩) (pool_nd s) sep
    have all : (k :: A) ++ pool E p ⊆ Q := fun {_} h =>
      (List.mem_append.mp h).elim (fun h => (List.mem_cons.mp h).elim
        (fun eq => eq.symm ▸ hq) (fun h => known h)) (fun h => paid h)
    have cnt := clean.length_le_of_subset all
    rw [List.length_append,List.length_cons,n.la] at cnt
    have := pool_len s
    omega
  exact diff fun {_} h => (tied _ (known h)).mp h

theorem receiver (s : Setup c R d u v E p L) (n : Normal c R u v E p L A W α t)
    (subW : W ⊆ E.take 5) (perm : (g :: U).Perm (pool E p))
    (game : Replay W [q,0,0] x Q x)
    (zeros : ∀ i ∈ U, x i = 0) (tail : ∀ i ∈ L, x i = 0) (short : Q.length ≤ d) :
    ∃ i, i ∉ Q ∧ x i = 0 := by
  by_cases seen : W ⊆ Q
  · obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil L s.tail
    have ju : j ∉ U := fun h => pool_outside s (perm.subset (List.mem_cons_of_mem _ h)) hj
    have nd := List.nodup_cons.mpr ⟨ju,(List.nodup_cons.mp (perm.symm.nodup (pool_nd s))).2⟩
    have away (i) (hi : i ∈ W) : i ∉ j :: U := by
      intro h
      rcases List.mem_cons.mp h with rfl | hu
      · exact s.disj (n.we hi) hj
      exact pool_miss s (subW hi) (perm.subset (List.mem_cons_of_mem _ hu))
    have size : Q.length < (W ++ j :: U).length := by
      rw [List.length_append,n.lw, List.length_cons]
      have := perm.length_eq
      rw [List.length_cons] at this
      have := pool_len s
      omega
    obtain ⟨i,hi,miss⟩ := untouched (append_nd n.wd nd away) size
    rcases List.mem_cons.mp ((List.mem_append.mp hi).resolve_left
      (fun hw => miss (seen hw))) with rfl | hu
    · exact ⟨_,miss,tail _ hj⟩
    exact ⟨_,miss,zeros _ hu⟩
  obtain ⟨i,_,miss,val⟩ := Delta.hidden_zero game seen
  exact ⟨i,miss,val⟩

#print axioms donor
#print axioms receiver

end Transfers.Triple.Switch
