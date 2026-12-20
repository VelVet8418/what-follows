import TriDuelBoard

/-!
# Lowering a tight peak without changing observed entries
-/

namespace Transfers.Triple

variable {m R d t : Nat} {c x y z w α : Row m} {u v : Int}
  {E L A W G M Q : List (Fin m)} {p i j a b h k l : Fin m}
variable {B C U D V X Y : List (Fin m)} {g f : Fin m}
variable {P F : List (Fin m)} {S T : List Nat} {q : Nat} {r : Row m}

theorem lower_peak (hx : Feasible c R x) (cut : One.Cut x 3 t (u+1) X)
    (hi : i ∈ X) (high : t < x i) (hj : j ∉ X) (low : x j < t)
    (space : x j < c j) (mi : i ∉ Q) (mj : j ∉ Q) :
    ∃ y, Feasible c R y ∧ ¬ AboveN y 3 u ∧ Agree Q y x := by
  have ij : i ≠ j := fun e => hj (e ▸ hi)
  obtain ⟨y,hy,tr⟩ := Batch.move_unit hx ij (by omega) space
  have sum := move_sum cut.nd tr
  rw [ite_eq_left hi,ite_eq_right hj] at sum
  refine ⟨y,hy,below_top (s := t) cut.nd cut.len ?_ ?_ ?_,
    (Batch.transfer_agree tr mi mj).symm⟩
  · have := cut.cap; omega
  · intro k hk
    by_cases ki : k = i
    · subst k
      have := tr.loss
      omega
    rw [← tr.off k ki (fun eq => hj (eq ▸ hk))]
    exact cut.high k hk
  · intro k hk
    by_cases kj : k = j
    · rw [kj,tr.gain]; omega
    rw [← tr.off k (fun eq => hk (eq ▸ hi)) kj]
    exact cut.low k hk

theorem pair_zero (hist : Replay W [q,0] z Q r) (miss : ¬ W ⊆ Q) :
    ∃ i ∈ W, i ∉ Q ∧ r i = 0 := by
  obtain ⟨P,F,tr,vals,_⟩ := hist
  have need : F ≠ [] := by
    intro eq
    apply miss
    intro i hi
    have := tr.perm.mem_iff.mpr hi
    rw [eq,List.append_nil] at this
    exact tr.asked this
  have size := congrArg List.length vals
  simp only [List.length_map,List.length_append,List.length_cons,List.length_nil] at size
  have := List.length_pos_iff.mpr need
  obtain ⟨i,hi,zero⟩ := List.mem_map.mp (show 0 ∈ F.map r by
    rw [(Trace.pieces vals).2]
    rcases (show P.length = 0 ∨ P.length = 1 by omega) with e | e <;> simp [e])
  exact ⟨i,tr.hidden hi,tr.free i hi,zero⟩

namespace Duel
variable (e : Duel c z R u M C a b Q t x g h D)
include e

theorem donor (md : M.Nodup) (cd : C.Nodup) (sep : ∀ i ∈ M, i ∉ C)
    (size : M.length + C.length = 4) (short : Q.length ≤ 3) :
    ∃ i ∈ g :: D, t < x i ∧ i ∉ Q := by
  by_cases gq : g ∈ Q
  · have missing : ¬ C ⊆ Q := by
      intro sub
      have all : M ++ C ⊆ Q :=
        fun {_} hi => (List.mem_append.mp hi).elim
          (fun hm => e.last gq hm) (fun hc => sub hc)
      have cnt := (append_nd md cd sep).length_le_of_subset all
      rw [List.length_append] at cnt
      omega
    obtain ⟨i,hi,notQ⟩ : ∃ i ∈ C, i ∉ Q := by
      apply Classical.byContradiction
      intro none
      exact missing fun {_} h => Decidable.byContradiction fun no => none ⟨_,h,no⟩
    exact ⟨i,List.mem_cons_of_mem _ (e.fixed hi),by have := e.high i hi;omega,notQ⟩
  · exact ⟨g,List.mem_cons_self,by rw [e.xg];omega,gq⟩

theorem receiver (wd : W.Nodup) (len : W.length = 2) (wm : ∀ i ∈ W, i ∉ M)
    (wc : ∀ i ∈ W, i ∉ C) (cap : ∀ i ∈ W, t ≤ c i) (pos : 0 < t)
    (hc : t ≤ c h) (tail : ∃ j, j ∉ W ∧ j ∉ M ∧ j ∉ C ∧ z j < min (c j) t)
    (short : Q.length ≤ 3) (game : Replay W [q,0] z Q r) :
    ∃ i, i ∉ g :: D ∧ mix W x r i < t ∧ mix W x r i < c i ∧ i ∉ Q := by
  by_cases paid : W ⊆ Q
  · have hw : h ∉ W := fun hi => wm h hi e.mh
    by_cases hq : h ∈ Q
    · obtain ⟨j,jw,jm,jc,free⟩ := tail
      have jh : j ≠ h := fun eq => jm (eq ▸ e.mh)
      have jq : j ∉ Q := by
        intro hit
        have nd := List.nodup_cons.mpr ⟨show j ∉ h :: W by simp [jh,jw],
          List.nodup_cons.mpr ⟨hw,wd⟩⟩
        have sub : j :: h :: W ⊆ Q := by
          intro i hi
          rcases List.mem_cons.mp hi with rfl | hi
          · exact hit
          rcases List.mem_cons.mp hi with rfl | hi
          · exact hq
          · exact paid hi
        have cnt := nd.length_le_of_subset sub
        rw [List.length_cons,List.length_cons,len] at cnt
        omega
      have low : mix W x r j < min (c j) t := by rw [mix_off _ _ jw,e.off j jm];exact free
      exact ⟨j,fun mem => (e.inside j mem).elim jm jc,by omega,by omega,jq⟩
    have low : mix W x r h = 0 := by rw [mix_off _ _ hw,e.xh]
    have away : h ∉ g :: D := by intro hh; have := e.cut.high h hh;have := e.xh;omega
    exact ⟨h,away,by omega,by omega,hq⟩
  obtain ⟨i,hi,iq,zero⟩ := pair_zero game paid
  have low : mix W x r i = 0 := by rw [mix_in _ _ hi,zero]
  have := cap i hi
  exact ⟨i,fun mem => (e.inside i mem).elim (wm i hi) (wc i hi),by omega,by omega,iq⟩

end Duel

#print axioms lower_peak
#print axioms Duel.receiver

end Transfers.Triple
