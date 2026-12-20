import HigherLast
import HigherExchange

/-!
# Two adjacent answer classes with opposite decisions

The d positions of O are all forced on a single play. At the final
question the two consecutive replies are possible. This produces a
uniform decision for every distribution of either residual total.
-/

namespace Transfers.Higher

open Transfers.Dimension Transfers.One

variable {m : Nat}

structure Floor (c : Row m) (R h k d s : Nat) (u v : Int)
    (O Y : List (Fin m)) : Prop where
  pos : ∀ t, 0 < c t
  ok : AdaptiveAtMost c R (voteN c h k u v) d
  lower : 2 ≤ d
  short : d < h
  ranks : h ≤ k
  level : 0 < s
  nd : O.Nodup
  yd : Y.Nodup
  ol : O.length = d
  yl : Y.length = k
  sep : ∀ b ∈ O, b ∉ Y
  large : ∀ a ∈ O ++ Y, s < c a
  tail : ∃ j, j ∉ O ∧ j ∉ Y

structure Live (c x : Row m) (R h k d s : Nat) (u v : Int)
    (O Y X : List (Fin m)) : Prop where
  hx : Feasible c R x
  cut : Cut x h s (u+1) X
  yes : voteN c h k u v x = true
  sum : (↑((O.map x).sum + (h-d)*s) : Int) = u+1
  raised : ∀ a ∈ O, s ≤ x a
  small : ∀ a ∈ Y, x a ≤ s

def Play (c : Row m) (R h k d s : Nat) (u v : Int)
    (O Y : List (Fin m)) (rule : Rule m) : Prop :=
  ∀ Q, Q.Nodup → Q.length ≤ d → ¬ O ⊆ Q →
  ∃ x X, Live c x R h k d s u v O Y X ∧ Follows rule Q x ∧
    (∃ a ∈ O, a ∉ Q ∧ s < x a) ∧
    ∃ w, w ∉ O ∧ w ∉ X ∧ w ∉ Q ∧ x w < s ∧ x w < c w

structure Fiber (c z : Row m) (R h k d s : Nat) (u v : Int)
    (O Y : List (Fin m)) (b : Fin m) : Prop extends Floor c R h k d s u v O Y where
  hz : Feasible c R z
  sum : (↑((O.map z).sum + (h-d)*s) : Int) = u+1
  raised : ∀ a ∈ O, s ≤ z a
  small : ∀ a ∈ Y, z a ≤ s
  last : b ∈ O
  high : s < z b
  pass : ∀ x, Feasible c R x → Agree O z x → PassN c h k u v x
  fail : ∀ y, Feasible c R y → Agree O (answerAt z b (z b-1)) y → ¬ PassN c h k u v y

variable {c x y : Row m} {R h k d s : Nat} {u v : Int}
  {O Y X : List (Fin m)} {a w : Fin m}

theorem high_inside (cut : Cut x h s u X) (high : s < x a) : a ∈ X :=
  Decidable.byContradiction fun e => Nat.not_lt_of_ge (cut.low a e) high

theorem reduced (cut : Cut x h s (u+1) X) (tr : Transfer a w x y)
    (high : s < x a) (wx : w ∉ X) (low : x w < s) : ¬ AboveN y h u := by
  have ax := high_inside cut high
  have sum := transfer_sum tr cut.nd
  rw [ite_eq_right wx,ite_eq_left ax] at sum
  have cap := cut.cap
  apply below_top (s := s) cut.nd cut.len (by omega)
  · intro e he
    by_cases ea : e = a
    · subst e
      have := tr.loss
      omega
    rw [← tr.off e ea (fun h => wx (h ▸ he))]
    exact cut.high e he
  · intro e he
    by_cases ew : e = w
    · subst e
      rw [tr.gain]
      exact low
    rw [← tr.off e (fun h => he (h ▸ ax)) ew]
    exact cut.low e he

theorem force_fiber (env : Floor c R h k d s u v O Y)
    {rule : Rule m} (play : Play c R h k d s u v O Y rule) :
    ∃ z b, Fiber c z R h k d s u v O Y b := by
  have pos := env.lower
  have amb (Q) (nq : Q.Nodup) (bound : Q.length ≤ d) (miss : ¬ O ⊆ Q) :
      OpenAt c R (voteN c h k u v) rule Q := by
    obtain ⟨x,X,live,obs,⟨a,_,aq,high⟩,w,_,wx,wq,low,room⟩ := play Q nq bound miss
    exact drop_at_cut live.hx live.cut live.yes obs
      ⟨a,high_inside live.cut high,aq,high⟩ ⟨w,wx,wq,low,room⟩
  obtain ⟨Q,b,last⟩ := forced_last env.ok env.nd env.ol (by omega) rule amb
  have bo : b ∈ O := last.perm.subset (by simp)
  have endLen := last.perm.length_eq.trans env.ol
  simp only [List.length_append,List.length_cons,List.length_nil] at endLen
  have miss : ¬ O ⊆ Q := fun sub => last.fresh (sub bo)
  obtain ⟨z,X,live,obs,⟨a,ao,aq,high⟩,w,wo,wx,_,low,room⟩ :=
    play Q last.nd (by omega) miss
  have eq : a = b := List.mem_singleton.mp
    ((List.mem_append.mp (last.perm.symm.subset ao)).resolve_left aq)
  subst a
  obtain ⟨r,hr,tr⟩ := Batch.move_unit live.hx (show b ≠ w from fun e => wo (e ▸ bo))
    (by omega) room
  have no := reduced live.cut tr high wx low
  have prior : Follows rule Q r := by
    apply follow_agree obs
    intro i hi
    have io := last.perm.subset (List.mem_append.mpr (.inl hi))
    exact tr.off i (fun e => last.fresh (e ▸ hi)) (fun e => wo (e ▸ io))
  refine ⟨z,b,env,live.hx,live.sum,live.raised,live.small,bo,high,?_,?_⟩
  · intro x hx same
    exact voteN_true.mp ((last.determines z x live.hx hx obs same).symm.trans live.yes)
  intro y hy same pass
  have agree : Agree O r y := by
    intro i hi
    have hval := same i hi
    by_cases ib : i = b
    · subst i
      simp [answerAt] at hval
      have := tr.loss
      omega
    rw [← tr.off i ib (fun e => wo (e ▸ hi))]
    simpa [answerAt,ib] using hval
  exact no (voteN_true.mp ((last.determines r y hr hy prior agree).trans
    (voteN_true.mpr pass))).1

end Transfers.Higher
