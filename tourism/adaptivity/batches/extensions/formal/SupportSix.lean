import SixTie
import TotalBase
namespace Transfers.Six
open Batch

variable {m R : Nat} {c x y : Row m} {Q P : List (Fin m)} {k : Fin m}
variable {f : Row m → Bool}

def Tight (R : Nat) (f : Row m → Bool) : Prop :=
  ∀ x, total x = R → f x = true → AboveN x 3 (↑R - 1)

def Accept (c : Row m) (R : Nat) (f : Row m → Bool) (Q : List (Fin m)) (x : Row m) : Prop :=
  ∀ y, Feasible c R y → Agree Q x y → f y = true

theorem vote_tight (c : Row m) (R h : Nat) (v : Int) :
    Tight R (voteN c 3 h (↑R - 1) v) := fun _ _ yes => (voteN_true.mp yes).1

theorem support (tight : Tight R f) (hx : Feasible c R x) (yes : f x = true) :
    ∃ W, List.Nodup W ∧ W.length = 3 ∧ (W.map x).sum = R ∧
      ∀ i, 0 < x i → i ∈ W := by
  obtain ⟨W,nd,len,sum⟩ := tight x hx.2 yes
  have mass := hx.2
  have := subtotal_le nd x
  refine ⟨W,nd,len,by omega,?_⟩
  intro i hi
  by_cases e : i ∈ W
  · exact e
  have := Gap.outside_zero (x := x) nd (by omega) e
  omega

theorem cap_three (tight : Tight R f) (hx : Feasible c R x) (yes : f x = true)
    (nd : P.Nodup) (pos : ∀ i ∈ P, 0 < x i) : P.length ≤ 3 := by
  obtain ⟨W,_,len,_,inc⟩ := support tight hx yes
  rw [← len]
  exact nd.length_le_of_subset (fun i hi => inc i (pos i hi))

theorem thin (tight : Tight R f) (pos : ∀ i, 0 < c i) (size : Q.length + 3 ≤ m)
    (hx : Feasible c R x) (acc : Accept c R f Q x) (seen : k ∈ Q) (pk : 0 < x k) :
    ∃ y, Feasible c R y ∧ Agree Q x y ∧ ∀ i, i ∉ Q → y i ≤ 1 := by
  suffices grow : ∀ (n : Nat) (z : Row m) (P : List (Fin m)),
      Feasible c R z → Agree Q x z → P.Nodup → (∀ i ∈ P, 0 < z i) →
      k ∈ P → 4 ≤ P.length + n →
      ∃ y, Feasible c R y ∧ Agree Q x y ∧ ∀ i, i ∉ Q → y i ≤ 1 by
    exact grow 3 x [k] hx (fun _ _ => rfl) (by simp) (by simpa using pk) (by simp) (by simp)
  intro n
  induction n with
  | zero =>
    intro z P hz same nd positive kp len
    have := cap_three tight hz (acc z hz same) nd positive
    omega
  | succ n ih =>
    intro z P hz same nd positive kp len
    by_cases ready : ∀ i, i ∉ Q → z i ≤ 1
    · exact ⟨z,hz,same,ready⟩
    obtain ⟨i,hi,large⟩ : ∃ i, i ∉ Q ∧ z i > 1 := by
      apply Classical.byContradiction
      exact fun no => ready (fun i out => Nat.le_of_not_gt (fun gt => no ⟨i,out,gt⟩))
    obtain ⟨W,_,lenW,_,inc⟩ := support tight hz (acc z hz same)
    have kw := inc k (positive k kp)
    obtain ⟨j,_,miss⟩ := untouched (Q := Q ++ W.erase k) (List.nodup_finRange m) (by
      rw [List.length_append,List.length_erase_of_mem kw,List.length_finRange]
      omega)
    have jq : j ∉ Q := fun mem => miss (List.mem_append_left _ mem)
    have jw : j ∉ W := fun mem => miss (List.mem_append_right _
      ((List.mem_erase_of_ne (show j ≠ k from fun eq => jq (eq ▸ seen))).mpr mem))
    have jp : j ∉ P := fun mem => jw (inc j (positive j mem))
    have zero : z j = 0 := Nat.eq_zero_of_not_pos (fun gt => jw (inc j gt))
    obtain ⟨w,hw,tr⟩ := move_unit hz (show i ≠ j by intro eq; subst j; omega)
      (by omega) (by rw [zero]; exact pos j)
    have aw : Agree Q x w := fun l hl => (same l hl).trans (transfer_agree tr hi jq l hl)
    refine ih w (j::P) hw aw (List.nodup_cons.mpr ⟨jp,nd⟩) ?_ (by simp [kp]) (by simp; omega)
    intro l hl
    by_cases lj : l = j
    · rw [lj,tr.gain]; omega
    have old := positive l ((List.mem_cons.mp hl).resolve_left lj)
    by_cases li : l = i
    · rw [li]; have := tr.loss; omega
    rw [← tr.off l li lj]; exact old




def extra (x : Row m) : Row m := fun i => x i - 1

theorem extra_le (x : Row m) (W : List (Fin m)) :
    (W.map x).sum ≤ W.length + (W.map (extra x)).sum := by
  induction W with
  | nil => simp
  | cons i W ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    have hi : extra x i = x i - 1 := rfl
    omega

/-- All replies constant true. Only observed coordinates can carry excess mass. -/
theorem read_budget (tight : Tight R f) (pos : ∀ i, 0 < c i)
    (size : Q.length + 3 ≤ m) (nd : Q.Nodup)
    (hx : Feasible c R x) (acc : Accept c R f Q x) (seen : k ∈ Q) (pk : 0 < x k) :
    R ≤ 3 + (Q.map (extra x)).sum := by
  obtain ⟨y,hy,ay,unit⟩ := thin tight pos size hx acc seen pk
  obtain ⟨W,nw,len,mass,_⟩ := support tight hy (acc y hy ay)
  have le := extra_le y W
  have sub := subtotal_le nw (extra y)
  have te : total (extra y) = (Q.map (extra x)).sum := by
    rw [total_supported (x := extra y) nd (by
      intro i miss
      have := unit i miss
      unfold extra
      omega)]
    exact congrArg List.sum (List.map_congr_left (by intro i hi; simp [extra,ay i hi]))
  omega

theorem budget_three {r j l : Fin m} (tight : Tight R f) (pos : ∀ i, 0 < c i)
    (size : 6 ≤ m) (rj : r ≠ j) (rl : r ≠ l) (jl : j ≠ l)
    (hx : Feasible c R x) (acc : Accept c R f [r,j,l] x) (seen : k ∈ [r,j,l]) (pk : 0 < x k) :
    R ≤ 3 + (x r - 1) + (x j - 1) + (x l - 1) := by
  have le := read_budget tight pos (by simpa using size) (by simp [rj,rl,jl]) hx acc seen pk
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,extra] at le
  omega

theorem capacity_three {r j l : Fin m} (tight : Tight R f) (pos : ∀ i, 0 < c i)
    (size : 6 ≤ m) (rj : r ≠ j) (rl : r ≠ l) (jl : j ≠ l)
    (hx : Feasible c R x) (acc : Accept c R f [r,j,l] x) (seen : k ∈ [r,j,l]) (pk : 0 < x k) :
    R ≤ c r + c j + c l := by
  have le := budget_three tight pos size rj rl jl hx acc seen pk
  have := pos r
  have := pos j
  have := pos l
  have := hx.1 r
  have := hx.1 j
  have := hx.1 l
  omega

#print axioms capacity_three
