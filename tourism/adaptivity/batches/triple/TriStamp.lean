import TriTrace
import TriPair

/-!
# Replacing the entries on a witness block

A replacement with the same sum preserves feasibility. A second-row
witness on the block is then unaffected.
-/

namespace Transfers.Triple

variable {m R d t : Nat} {c x y z w α : Row m} {u v : Int}
  {E L A W G M Q : List (Fin m)} {p i j a b : Fin m}
variable {B C U D V X Y : List (Fin m)} {g f : Fin m}

variable {P F : List (Fin m)} {S T : List Nat} {r : Row m} {a₀ b₀ : Nat}

theorem mix_in (x y : Row m) (hi : i ∈ W) : mix W x y i = y i := by simp [mix, hi]

theorem mix_off (x y : Row m) (hi : i ∉ W) : mix W x y i = x i := by simp [mix, hi]

theorem mix_feasible (hx : Feasible c R x) (nd : W.Nodup)
    (eq : (W.map x).sum = (W.map y).sum) (fit : ∀ i ∈ W, y i ≤ c i) :
    Feasible c R (mix W x y) := by
  refine ⟨?_, ?_⟩
  · intro k
    by_cases h : k ∈ W
    · rw [mix_in _ _ h]
      exact fit k h
    · rw [mix_off _ _ h]
      exact hx.1 k
  · rw [← hx.2]
    apply total_eq_of_partial_sum nd (fun i hi => mix_off _ _ hi)
    rw [List.map_congr_left (g := y) (fun _ h => mix_in x y h), eq]

theorem mix_cut (cut : One.Cut x 3 t u X) (disj : ∀ i ∈ W, i ∉ X)
    (small : ∀ i ∈ W, y i ≤ t) : One.Cut (mix W x y) 3 t u X := by
  have fixed (i) (hi : i ∈ X) : mix W x y i = x i :=
    mix_off _ _ (fun h => disj i h hi)
  refine ⟨cut.nd, cut.len, by rw [List.map_congr_left fixed, cut.cap], ?_, ?_⟩
  · intro i hi
    rw [fixed i hi]
    exact cut.high i hi
  · intro i hi
    by_cases h : i ∈ W
    · rw [mix_in _ _ h]
      exact small i h
    · rw [mix_off _ _ h]
      exact cut.low i hi

theorem mix_agree (out : ∀ i ∈ Q, i ∉ V) (off : ∀ i, i ∉ V → x i = z i)
    (repl : ∀ i, i ∉ W → r i = z i) : Agree Q (mix W x r) r := by
  intro i hi
  by_cases h : i ∈ W
  · exact mix_in _ _ h
  · rw [mix_off _ _ h, repl i h, off i (out i hi)]

theorem mix_fixed (disj : ∀ i ∈ W, i ∉ V) (x y : Row m) :
    Agree V (mix W x y) x := fun _ hi => mix_off _ _ (fun h => disj _ h hi)

namespace Trace
variable (h : Trace Q W P F)
include h

theorem values (vals : (P ++ F).map r = S) : (W.map r).Perm S :=
  (h.perm.symm.map r).trans (List.Perm.of_eq vals)

theorem size (nd : W.Nodup) : P.length ≤ Q.length :=
  (List.nodup_append.mp (h.perm.symm.nodup nd)).1.length_le_of_subset h.asked

theorem full (nd : W.Nodup) (size : Q.length ≤ P.length) : Q ⊆ W := by
  have seen := (List.nodup_append.mp (h.perm.symm.nodup nd)).1
  intro i hi
  by_cases iw : i ∈ W
  · exact iw
  have miss : i ∉ P := fun e => iw (h.inside e)
  have sub : i :: P ⊆ Q := by
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hp
    · exact hi
    · exact h.asked hp
  have le := (List.nodup_cons.mpr ⟨miss,seen⟩).length_le_of_subset sub
  rw [List.length_cons] at le
  omega

theorem change (nd : W.Nodup) (vals : (P ++ F).map r = S) (off : ∀ k, k ∉ W → r k = z k)
    (len : W.length = T.length) (same : S.take P.length = T.take P.length) :
    ∃ w, Replay W T z Q w ∧ Agree Q w r := by
  obtain ⟨w,ord,away⟩ := assign _ _ (h.perm.symm.nodup nd) (h.perm.length_eq.trans len) z
  have ext (k) (hk : k ∉ W) : w k = z k := away k (fun e => hk (h.perm.subset e))
  refine ⟨w,⟨P,F,h,ord,ext⟩,?_⟩
  intro k hk
  by_cases hw : k ∈ W
  · exact same_past ord vals same.symm k (h.known hk hw)
  · exact (ext k hw).trans (off k hw).symm

omit h in
theorem pieces (vals : (P ++ F).map r = S) :
    P.map r = S.take P.length ∧ F.map r = S.drop P.length := by
  rw [← vals, ← List.map_take, List.take_left, ← List.map_drop, List.drop_left]
  exact ⟨rfl,rfl⟩

end Trace

theorem first_same {S T : List Nat} (a : Nat) {n : Nat} (short : n ≤ 1) :
    (a :: S).take n = (a :: T).take n := by
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> rfl

theorem perm_bound (vals : (W.map r).Perm S) (bound : ∀ n ∈ S, n ≤ t)
    (i) (hi : i ∈ W) : r i ≤ t := bound _ (vals.mem_iff.mp (List.mem_map_of_mem hi))

#print axioms mix_feasible
#print axioms Trace.change

end Transfers.Triple
