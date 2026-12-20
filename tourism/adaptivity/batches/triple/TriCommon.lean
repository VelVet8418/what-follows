import TriSwitchRun
import TriGaps
import TriLaws

/-!
# A single witness triple for a fixed naming of the rows
-/

namespace Transfers.Triple

variable {m R d t : Nat} {c x y z w α : Row m} {u v : Int}
  {E L A W G M Q : List (Fin m)} {p i j a b h k l : Fin m}
variable {B C U D V X Y : List (Fin m)} {g f : Fin m}
variable {P F : List (Fin m)} {S T : List Nat} {q : Nat} {r : Row m}
variable {β : Row m} {t' : Nat}

namespace Switch

theorem rule (s : Setup c R d u v E p L) (up : Upper c R d u v E p L)
    (n : Normal c R u v E p L A W α t) (n' : Normal c R u v E p L B Y β t)
    (aw : (A ++ W).Perm (E.take 5)) (by' : (B ++ Y).Perm (E.take 5))
    (high : ∀ i ∈ A, t+1 ≤ α i) (high' : ∀ i ∈ B, t+1 ≤ β i)
    (same : ∀ i ∈ A, i ∈ B → α i = β i) : Y.Perm W := by
  apply Classical.byContradiction
  intro diff
  have e : Match A W α B Y β :=
    ⟨n.wd,n'.wd,n'.lw.trans n.lw.symm,n.aw,n'.aw,aw.trans by'.symm,same⟩
  have len : (pool E p).length = (replies d t).length := by
    have := pool_len s
    have := s.three
    simp only [replies,List.length_append,List.length_replicate,List.length_singleton]
    omega
  obtain ⟨w,hw⟩ := replay_start α (pool_nd s) len
  obtain ⟨r,hr⟩ := start (A := A) (α := α) (B := B) (Y := Y) (β := β)
    (q := J R u) n.wd n.lw
  let H := Overlay (pool E p) (Replay (pool E p) (replies d t) α)
    (Pick A W α B Y β (J R u))
  have advance : Extends H := Extends.overlay _ (replay_step (pool_nd s)) e.step
  apply obstruction s.ok advance (show H [] (mix (pool E p) r w) from ⟨_,_,hw,hr,rfl⟩)
  rintro Q _ _ ⟨w,r,play,side,rfl⟩ short
  rcases side with left | right
  · exact opposite s up n high aw (fun _ h => by'.subset (List.mem_append_left _ h))
      (e.separate diff) play left short
  · exact opposite s up n' high' by' (fun _ h => aw.subset (List.mem_append_left _ h))
      (e.symm.separate (fun eq => diff eq.symm)) play right short

end Switch

theorem common (s : Setup c R d u v E p L) (up : Upper c R d u v E p L)
    (n : Normal c R u v E p L A W α t) (n' : Normal c R u v E p L B Y β t') :
    Y.Perm W := by
  obtain ⟨D,F,γ,δ,l,one,two,aw,by',eq | ⟨hi,hj,same⟩⟩ := synchronize s up n n'
  · exact eq
  exact Switch.rule s up one two aw by' hi hj same

theorem laws (s : Setup c R d u v E p L) : Laws c R d u v E p L :=
  ⟨upper s,fun n => j_le_k s (upper s) n,fun n => tail_bound s (upper s) n,
    fun n n' => common s (upper s) n n',fun n => gap_p s n,
    fun n => gap_l s n,fun n => reserve_zero s n⟩

#print axioms common
#print axioms laws

end Transfers.Triple
