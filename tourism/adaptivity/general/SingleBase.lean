import PairTools
import TopTools
import Parts
import MassTools

/-!
# Peak witnesses for an already passing second row

A cut records h selected coordinates, their sum, and a separating value s.
The separation permits ties. Increasing one outside coordinate above s
or decreasing one inside coordinate down to s has a controlled effect.
-/

namespace Transfers.One

variable {m : Nat}

structure Cut (x : Row m) (h s : Nat) (u : Int) (X : List (Fin m)) : Prop where
  nd : X.Nodup
  len : X.length = h
  cap : (↑(X.map x).sum : Int) = u
  high : ∀ t ∈ X, s ≤ x t
  low : ∀ t, t ∉ X → x t ≤ s

/-- Preserve the locations W in the second-row witness. -/
def Supports (x : Row m) (k : Nat) (v : Int) (W : List (Fin m)) : Prop :=
  ∃ Y : List (Fin m), Y.Nodup ∧ Y.length = k ∧ W ⊆ Y ∧ v < (↑(Y.map x).sum : Int)

/-- Two endpoint rows. The selected set X in the first row reaches u and
    u+1 respectively. Both second-row witnesses contain all of W. -/
structure Endpoints (c z : Row m) (R h k s : Nat) (u v : Int)
    (W X : List (Fin m)) (x y : Row m) : Prop where
  hx : Feasible c R x
  hy : Feasible c R y
  cut : Cut x h s u X
  att : s ∈ X.map x
  raised : Cut y h s (u + 1) X
  sep : ∀ a ∈ W, a ∉ X
  fixed : ∀ a ∈ W, x a = z a ∧ y a = z a
  left : Supports (other c x) k v W
  right : Supports (other c y) k v W

variable {c z x y : Row m} {R h k s : Nat} {u v : Int}
variable {X Y W B Q : List (Fin m)} {a b : Fin m}

theorem Cut.fails (cut : Cut x h s u X) : ¬ AboveN x h u :=
  below_top cut.nd cut.len (Int.le_of_eq cut.cap) cut.high cut.low

theorem Cut.passes (cut : Cut y h s (u + 1) X) : AboveN y h u :=
  ⟨X, cut.nd, cut.len, by rw [cut.cap]; omega⟩

theorem Endpoints.flip (ends : Endpoints c z R h k s u v W X x y) :
    voteN c h k u v x ≠ voteN c h k u v y := by
  obtain ⟨T, nd, len, _, above⟩ := ends.right
  have py : voteN c h k u v y = true :=
    voteN_true.mpr ⟨ends.raised.passes, T, nd, len, above⟩
  exact fun eq => ends.cut.fails (voteN_true.mp (eq.trans py)).1

theorem Endpoints.passing (ends : Endpoints c z R h k s u v W X x y) :
    voteN c h k u v y = true := by
  obtain ⟨T, nd, len, _, above⟩ := ends.right
  exact voteN_true.mpr ⟨ends.raised.passes, T, nd, len, above⟩

/-- Move one unit across the cut in the passing completion. Its peak
    drops to u while the given observations remain unchanged. -/
theorem restore (hy : Feasible c R y) (cut : Cut y h s (u + 1) X)
    (ha : a ∈ X) (high : s < y a) (hb : b ∉ X) (low : y b < s) (room : s ≤ c b)
    (ma : a ∉ Q) (mb : b ∉ Q) :
    ∃ w, Feasible c R w ∧ ¬ AboveN w h u ∧ Agree Q w y := by
  have ab : a ≠ b := fun eq => hb (eq ▸ ha)
  have nd : [a, b].Nodup := by simp [ab]
  obtain ⟨w, hw, wa, wb, off⟩ := fill_pair (r := y) (s := y a - 1) (t := y b + 1)
    hy nd (List.Perm.refl _) (fun _ _ => rfl) (by simp)
    (by have := hy.1 a; omega) (by omega) (by simp; omega)
  have rest : (X.erase a).map w = (X.erase a).map y := by
    apply List.map_congr_left
    intro t ht
    obtain ⟨ta, inX⟩ := cut.nd.mem_erase_iff.mp ht
    exact off t ta (fun eq => hb (eq ▸ inX))
  have cap : (↑(X.map w).sum : Int) = u := by
    have old := cut.cap
    rw [((List.perm_cons_erase ha).map y).sum_nat, List.map_cons, List.sum_cons] at old
    rw [((List.perm_cons_erase ha).map w).sum_nat, List.map_cons, List.sum_cons, rest]
    omega
  refine ⟨w, hw, Cut.fails (s := s) ⟨cut.nd, cut.len, cap, ?_, ?_⟩, ?_⟩
  · intro t ht
    by_cases ta : t = a
    · subst t
      omega
    · rw [off t ta (fun eq => hb (eq ▸ ht))]
      exact cut.high t ht
  · intro t ht
    by_cases tb : t = b
    · subst t
      omega
    · rw [off t (fun eq => ht (eq.symm ▸ ha)) tb]
      exact cut.low t ht
  · intro t ht
    exact off t (fun eq => ma (eq ▸ ht)) (fun eq => mb (eq ▸ ht))

/-- There is a strict gain if an outside entry overtakes a minimum
    selected entry, even when the original maximum was tied. -/
theorem overtake (cut : Cut x h s u X) (att : s ∈ X.map x)
    (same : ∀ t ∈ X, y t = x t) (outside : b ∉ X) (gain : s < y b) :
    AboveN y h u := by
  obtain ⟨a, ha, ax⟩ := List.mem_map.mp att
  have miss : b ∉ X.erase a := fun h => outside (List.mem_of_mem_erase h)
  have rest : (X.erase a).map y = (X.erase a).map x :=
    List.map_congr_left fun t ht => same t (List.mem_of_mem_erase ht)
  have len := cut.len
  have nonempty := List.length_pos_of_mem ha
  refine ⟨b :: X.erase a, List.nodup_cons.mpr ⟨miss, cut.nd.erase _⟩, ?_, ?_⟩
  · rw [List.length_cons, List.length_erase_of_mem ha]
    omega
  · have old := cut.cap
    rw [((List.perm_cons_erase ha).map x).sum_nat, List.map_cons, List.sum_cons] at old
    rw [List.map_cons, List.sum_cons, rest]
    omega

end Transfers.One
