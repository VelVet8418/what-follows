import DimReply

/-!
# The last question on a forced set

Suppose a reply rule permits opposite completions whenever a set of d
columns has not been entirely asked. A solving tree of depth d then
reaches a last question in that set. Once the preceding d-1 replies
are fixed, each possible answer determines the decision on its whole
class of feasible completions.
-/

namespace Transfers.Higher

open Transfers.Dimension

variable {m : Nat} {c x y : Row m} {f : Row m → Bool} {R d : Nat}
  {Q O : List (Fin m)} {i : Fin m} {rule : Rule m}

theorem follow_agree (follows : Follows rule Q x) (same : Agree Q x y) :
    Follows rule Q y := by
  intro A i C eq
  exact (same i (by simp [eq])).symm.trans (follows A i C eq)

theorem follow_init (follows : Follows rule (Q ++ [i]) x) : Follows rule Q x := by
  intro A j C eq
  exact follows A j (C ++ [i]) (by simp [eq])

structure Last (c : Row m) (R : Nat) (f : Row m → Bool) (rule : Rule m)
    (O Q : List (Fin m)) (i : Fin m) : Prop where
  nd : Q.Nodup
  fresh : i ∉ Q
  perm : (Q ++ [i]).Perm O
  determines : ∀ x y, Feasible c R x → Feasible c R y → Follows rule Q x →
    Agree O x y → f x = f y

private theorem stop (tree : Tree m) (left : Nat) (tiny : left = 0)
    (rx : Runs tree left f x) (ry : Runs tree left f y) : f x = f y := by
  cases tree with
  | leaf _ => exact rx.1.symm.trans ry.1
  | ask _ _ => have := rx.positive; omega

theorem forced_last (ok : AdaptiveAtMost c R f d)
    (no : O.Nodup) (size : O.length = d) (pos : 0 < d)
    (rule : Rule m)
    (amb : ∀ Q, Q.Nodup → Q.length ≤ d → ¬ O ⊆ Q → OpenAt c R f rule Q) :
    ∃ Q i, Last c R f rule O Q i := by
  obtain ⟨tree, solves, depth⟩ := ok
  have walk (tree : Tree m) (Q : List (Fin m)) (left : Nat)
      (nd : Q.Nodup) (len : Q.length + left ≤ d) (small : Q.length < d)
      (runs : ∀ x, Feasible c R x → Follows rule Q x → Runs tree left f x) :
      ∃ P i, Last c R f rule O P i := by
    induction tree generalizing Q left with
    | leaf b =>
      obtain ⟨x,y,hx,hy,flip,seen,same⟩ := amb Q nd (by omega)
        (fun sub => by have := no.length_le_of_subset sub; omega)
      exact False.elim (flip ((runs x hx seen).1.symm.trans
        (runs y hy (follow_agree seen same)).1))
    | ask i next ih =>
      obtain ⟨z,_,hz,_,_,seen,_⟩ := amb Q nd (by omega)
        (fun sub => by have := no.length_le_of_subset sub; omega)
      have := (runs z hz seen).positive
      by_cases known : i ∈ Q
      · obtain ⟨A,C,eq⟩ := List.mem_iff_append.mp known
        apply ih (rule A i) Q (left-1) nd (by omega) small
        exact fun w hw prior => (runs w hw prior).next (prior A i C eq)
      have fresh : (Q ++ [i]).Nodup := by
        refine List.nodup_append.mpr ⟨nd, by simp, ?_⟩
        intro a ha b hb e
        exact known ((e.trans (List.mem_singleton.mp hb)) ▸ ha)
      by_cases more : 1 < left
      · apply ih (rule Q i) (Q ++ [i]) (left-1) fresh (by simp; omega) (by simp; omega)
        intro w hw prior
        exact (runs w hw (follow_init prior)).next (prior Q i [] rfl)
      have decides (x y) (hx : Feasible c R x) (hy : Feasible c R y)
          (prior : Follows rule Q x) (same : Agree (Q ++ [i]) x y) : f x = f y := by
        have prev : Agree Q x y := fun a ha => same a (by simp [ha])
        have val := same i (by simp)
        exact stop (next (y i)) (left-1) (by omega)
          ((runs x hx prior).next val)
          ((runs y hy (follow_agree prior prev)).next rfl)
      have le : (Q ++ [i]).length ≤ d := by simp; omega
      have sub : O ⊆ Q ++ [i] := by
        apply Classical.byContradiction
        intro miss
        obtain ⟨x,y,hx,hy,flip,prior,same⟩ := amb _ fresh le miss
        exact flip (decides x y hx hy (follow_init prior) same)
      have pm := (List.perm_ext_iff_of_nodup fresh no)
      have rev : Q ++ [i] ⊆ O := by
        intro a ha
        apply Decidable.byContradiction
        intro miss
        have nd' := List.nodup_cons.mpr ⟨miss,no⟩
        have sum := nd'.length_le_of_subset (show a :: O ⊆ Q ++ [i] from
          fun {b} hb => (List.mem_cons.mp hb).elim (fun e => e ▸ ha) (fun h => sub h))
        rw [List.length_cons] at sum
        omega
      exact ⟨Q,i,nd,known,pm.mpr (fun _ => ⟨fun h => rev h,fun h => sub h⟩),
        fun x y hx hy prior same => decides x y hx hy prior (fun a ha => same a (rev ha))⟩
  exact walk tree [] d (by simp) (by simp) pos
    (fun x hx _ => ⟨solves x hx,depth x hx⟩)

#print axioms forced_last

end Transfers.Higher
