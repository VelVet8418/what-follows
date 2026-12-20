import TriHoldBack

/-!
# Choosing between two companion pairs

Before a query distinguishes the two pairs, all answers given so far
work for both. At the first such query select the pair omitting it.
-/

namespace Transfers.Triple.Switch

variable {m R d t : Nat} {c x y z w α : Row m} {u v : Int}
  {E L A W G M Q : List (Fin m)} {p i j a b k l : Fin m}
variable {B C U D V X Y : List (Fin m)} {g f : Fin m}
variable {P F : List (Fin m)} {S T : List Nat} {q : Nat} {r : Row m}
variable {β : Row m}

def base (A : List (Fin m)) (α : Row m) : Row m :=
  fun i => if i ∈ A then α i else 0

def Omitted (A B Q : List (Fin m)) : Prop :=
  ∃ i ∈ Q, i ∈ B ∧ i ∉ A

def Tied (A B Q : List (Fin m)) : Prop :=
  ∀ i ∈ Q, i ∈ A ↔ i ∈ B

def Side (A W : List (Fin m)) (α : Row m) (B : List (Fin m))
    (q : Nat) (Q : List (Fin m)) (r : Row m) : Prop :=
  (Omitted A B Q ∨ Tied A B Q) ∧ Replay W [q,0,0] (base A α) Q r

def Pick (A W : List (Fin m)) (α : Row m) (B Y : List (Fin m)) (β : Row m)
    (q : Nat) (Q : List (Fin m)) (r : Row m) : Prop :=
  Side A W α B q Q r ∨ Side B Y β A q Q r

structure Match (A W : List (Fin m)) (α : Row m) (B Y : List (Fin m)) (β : Row m)
    : Prop where
  wd : W.Nodup
  yd : Y.Nodup
  len : Y.length = W.length
  aw : ∀ i ∈ A, i ∉ W
  by' : ∀ i ∈ B, i ∉ Y
  same : (A ++ W).Perm (B ++ Y)
  agree : ∀ i ∈ A, i ∈ B → α i = β i

theorem start (nd : W.Nodup) (len : W.length = 3) :
    ∃ r, Pick A W α B Y β q [] r := by
  obtain ⟨r,hr⟩ := replay_start (base A α) nd (show W.length = [q,0,0].length from len)
  exact ⟨r,.inl ⟨.inr (by simp [Tied]),hr⟩⟩

namespace Match
variable (h : Match A W α B Y β)
include h

theorem symm : Match B Y β A W α :=
  ⟨h.yd,h.wd,h.len.symm,h.by',h.aw,h.same.symm,fun _ hb ha => (h.agree _ ha hb).symm⟩

theorem change (tied : Tied A B Q) (game : Replay W [q,0,0] (base A α) Q r) :
    ∃ w, Replay Y [q,0,0] (base B β) Q w ∧ Agree Q r w := by
  have seen (i) (hi : i ∈ Q) : i ∈ Y ↔ i ∈ W := by
    have eq := tied i hi
    by_cases ha : i ∈ A
    · exact iff_of_false (h.by' i (eq.mp ha)) (h.aw i ha)
    have hb : i ∉ B := fun e => ha (eq.mpr e)
    simpa only [List.mem_append,ha,hb,false_or] using (h.same.mem_iff (a := i)).symm
  obtain ⟨w,hw,same⟩ := replay_exchange game h.wd h.yd h.len seen
  refine ⟨_,hw.rebase (base B β),same.trans ?_⟩
  intro i hi
  by_cases hy : i ∈ Y
  · exact (mix_in _ _ hy).symm
  rw [hw.written.2 _ hy,mix_off _ _ hy]
  by_cases ha : i ∈ A
  · have hb := (tied i hi).mp ha
    simp [base,ha,hb,h.agree i ha hb]
  · have hb : i ∉ B := fun e => ha ((tied i hi).mpr e)
    simp [base,ha,hb]

theorem next (nd : Q.Nodup) (side : Side A W α B q Q r) (fresh : i ∉ Q) :
    ∃ w, Pick A W α B Y β q (i :: Q) w ∧ Agree Q r w := by
  obtain ⟨status,game⟩ := side
  by_cases keep : Omitted A B (i :: Q) ∨ Tied A B (i :: Q)
  · obtain ⟨w,hw,same⟩ := replay_step h.wd nd game i fresh
    exact ⟨w,.inl ⟨keep,hw⟩,same⟩
  have tied := status.resolve_left (by
    rintro ⟨a,ha,hb,miss⟩
    exact keep (.inl ⟨a,List.mem_cons_of_mem _ ha,hb,miss⟩))
  have now : Omitted B A (i :: Q) := by
    apply Classical.byContradiction
    intro nope
    apply keep
    right
    intro k hk
    exact ⟨fun ha => Decidable.byContradiction fun hb => nope ⟨k,hk,ha,hb⟩,
      fun hb => Decidable.byContradiction fun ha => keep (.inl ⟨k,hk,hb,ha⟩)⟩
  obtain ⟨w,hw,same⟩ := h.change tied game
  obtain ⟨y,hy,past⟩ := replay_step h.yd nd hw i fresh
  exact ⟨y,.inr ⟨.inl now,hy⟩,same.trans past⟩

theorem step : Extends (Pick A W α B Y β q) := by
  intro Q r nd hist i fresh
  rcases hist with left | right
  · exact h.next nd left fresh
  obtain ⟨w,hw,past⟩ := h.symm.next nd right fresh
  exact ⟨w,Or.symm hw,past⟩

end Match

#print axioms Match.step

end Transfers.Triple.Switch
