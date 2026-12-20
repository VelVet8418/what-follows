import TriReserveLast

/-!
# Reserving one of two specified positions

Whichever special position is observed first receives its value from z.
All other positions in the block follow the list S.
-/

namespace Transfers.Triple

variable {m R d t : Nat} {c x y z w α : Row m} {u v : Int}
  {E L A W G M Q : List (Fin m)} {p i j h : Fin m}
variable {B C U D V X Y : List (Fin m)} {g f : Fin m}
variable {P F : List (Fin m)} {a b : Nat} {r : Row m}

variable {S : List Nat}

theorem replay_exchange (game : Replay M S z Q r) (old : M.Nodup) (nd : V.Nodup)
    (size : V.length = M.length) (seen : ∀ k ∈ Q, k ∈ V ↔ k ∈ M) :
    ∃ w, Replay V S z Q w ∧ Agree Q r w := by
  obtain ⟨P,F,tr,vals,off⟩ := game
  have sub : P ⊆ V := fun {_} hp => (seen _ (tr.asked hp)).mpr (tr.inside hp)
  have pn := (List.nodup_append.mp (tr.perm.symm.nodup old)).1
  have perm := detached nd pn sub
  have new : Trace Q V P (rest V P) :=
    ⟨perm,tr.asked,fun k hk hq => (mem_rest.mp hk).2
      (tr.known hq ((seen _ hq).mp (mem_rest.mp hk).1))⟩
  have len := (tr.values vals).length_eq
  rw [List.length_map] at len
  obtain ⟨w,ord,away⟩ := assign _ _ (perm.symm.nodup nd)
    (perm.length_eq.trans (size.trans len)) z
  have away' (k) (hk : k ∉ V) := away k (fun h => hk (perm.subset h))
  refine ⟨w,⟨P,_,new,ord,away'⟩,?_⟩
  intro k hk
  by_cases hm : k ∈ M
  · exact same_past vals ord rfl k (tr.known hk hm)
  · exact (off k hm).trans (away' k (fun e => hm ((seen k hk).mp e))).symm

structure Options (M : List (Fin m)) (i j : Fin m) : Prop where
  nd : M.Nodup
  left : i ∈ M
  right : j ∈ M
  ne : i ≠ j

def Choice (M : List (Fin m)) (i j : Fin m) (S : List Nat) (z : Row m)
    (Q : List (Fin m)) (r : Row m) : Prop :=
  ∃ h, (h = i ∨ h = j) ∧ (i ∈ Q ∨ j ∈ Q → h ∈ Q) ∧ Replay (M.erase h) S z Q r

namespace Options
variable (o : Options M i j)
include o

theorem member (sp : h = i ∨ h = j) : h ∈ M := by
  rcases sp with rfl | rfl
  · exact o.left
  · exact o.right

theorem start (z : Row m) (len : M.length = S.length + 1) :
    ∃ r, Choice M i j S z [] r := by
  obtain ⟨r,start⟩ := replay_start z (o.nd.erase i)
    (show (M.erase i).length = S.length by rw [List.length_erase_of_mem o.left,len];omega)
  exact ⟨r,i,.inl rfl,by simp,start⟩

theorem step : Extends (Choice M i j S z) := by
  rintro Q r nd ⟨h,sp,first,game⟩ k fresh
  by_cases keep : i ∈ k :: Q ∨ j ∈ k :: Q → h ∈ k :: Q
  · obtain ⟨w,next,eq⟩ := replay_step (o.nd.erase h) nd game k fresh
    exact ⟨w,⟨h,sp,keep,next⟩,eq⟩
  have unseen : h ∉ Q := fun e => keep (fun _ => List.mem_cons_of_mem k e)
  have none : ¬ (i ∈ Q ∨ j ∈ Q) := fun e => unseen (first e)
  have spec : k = i ∨ k = j := by
    apply Decidable.byContradiction
    intro no
    apply keep
    intro seen
    simp only [List.mem_cons] at seen
    exact False.elim (seen.elim (fun h => h.elim (fun e => no (.inl e.symm))
      (fun e => none (.inl e))) (fun h => h.elim (fun e => no (.inr e.symm))
      (fun e => none (.inr e))))
  have sk := o.member spec
  have sh := o.member sp
  have same (a) (ha : a ∈ Q) : a ∈ M.erase k ↔ a ∈ M.erase h := by
    have ak : a ≠ k := fun e => fresh (e ▸ ha)
    have ah : a ≠ h := fun e => unseen (e ▸ ha)
    rw [List.mem_erase_of_ne ak,List.mem_erase_of_ne ah]
  obtain ⟨r',game',eq⟩ := replay_exchange game (o.nd.erase h) (o.nd.erase k)
    (by rw [List.length_erase_of_mem sk,List.length_erase_of_mem sh]) same
  obtain ⟨w,next,past⟩ := replay_step (o.nd.erase k) nd game' k fresh
  exact ⟨w,⟨k,spec,fun _ => List.mem_cons_self,next⟩,eq.trans past⟩

end Options

#print axioms Options.step

end Transfers.Triple
