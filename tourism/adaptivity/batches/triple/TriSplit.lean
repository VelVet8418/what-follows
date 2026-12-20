import TriStamp

/-!
# Two splits of a triple, indistinguishable on the first answer
-/

namespace Transfers.Triple

variable {m R d t : Nat} {c x y z w α : Row m} {u v : Int}
  {E L A W G M Q : List (Fin m)} {p i j h : Fin m}
variable {B C U D V X Y : List (Fin m)} {g f : Fin m}
variable {P F : List (Fin m)} {a b : Nat} {r : Row m}

structure Split (c : Row m) (v : Int) (W : List (Fin m)) (t a b : Nat) : Prop where
  wd : W.Nodup
  lw : W.length = 3
  room : ∀ i ∈ W, t + 1 ≤ c i
  sa : a ≤ t
  sb : b ≤ t
  pb : 1 ≤ b
  pass : v + (↑(a + t + b) : Int) < ↑(W.map c).sum

def Written (W : List (Fin m)) (x y : Row m) (S : List Nat) : Prop :=
  (W.map y).Perm S ∧ ∀ k, k ∉ W → y k = x k

theorem Replay.written {S : List Nat} (h : Replay W S x Q y) :
    Written W x y S := by
  obtain ⟨_,_,tr,vals,off⟩ := h
  exact ⟨tr.values vals,off⟩

theorem Replay.rebase {S : List Nat} (h : Replay W S x Q y) (z : Row m) :
    Replay W S z Q (mix W z y) := by
  obtain ⟨P,F,tr,vals,_⟩ := h
  exact ⟨P,F,tr,(List.map_congr_left (fun _ hi => mix_in z y (tr.perm.subset hi))).trans vals,
    fun _ hi => mix_off z y hi⟩

namespace Split
variable (s : Split c v W t a b)
include s

theorem standard (vals : (W.map y).Perm [a,t,b]) : ∀ i ∈ W, y i ≤ t := by
  apply perm_bound vals
  intro k hk
  simp at hk
  have := s.sa
  have := s.sb
  omega

theorem known (hx : Feasible c R x) (mass : (W.map x).sum = a + t + b)
    {S : List Nat} (wr : Written W x y S) (sum : S.sum = a + t + b)
    (small : ∀ i ∈ W, y i ≤ t + 1) :
    Feasible c R y ∧ AboveN (other c y) 3 v := by
  have eq := wr.1.sum_nat.trans sum
  have hy : Feasible c R y := by
    refine ⟨?_, (total_eq_of_partial_sum s.wd wr.2 (eq.trans mass.symm)).trans hx.2⟩
    intro i
    by_cases hi : i ∈ W
    · exact Nat.le_trans (small i hi) (s.room i hi)
    · rw [wr.2 i hi]
      exact hx.1 i
  have := sum_other hy W
  have := s.pass
  exact ⟨hy,W,s.wd,s.lw,by omega⟩

theorem base (hx : Feasible c R x) (mass : (W.map x).sum = a + t + b)
    (wr : Written W x y [a,t,b]) :
    Feasible c R y ∧ AboveN (other c y) 3 v :=
  s.known hx mass wr (by simp; omega) (fun i h =>
    Nat.le_trans (s.standard wr.1 i h) (Nat.le_succ t))

theorem shift (hx : Feasible c R x) (mass : (W.map x).sum = a + t + b)
    (cut : One.Cut x 3 t u (g :: D)) (away : ∀ i ∈ W, i ∉ g :: D)
    (xg : x g = t) (wr : Written W x y [a,t+1,b-1]) :
    Feasible c R y ∧ voteN c 3 3 u v y = true := by
  have small : ∀ i ∈ W, y i ≤ t + 1 := by
    apply perm_bound wr.1
    intro k hk
    simp at hk
    have := s.sa
    have := s.sb
    omega
  obtain ⟨hy,yes⟩ := s.known hx mass wr (by simp; have := s.pb; omega) small
  have att : t ∈ (g :: D).map x := by simp [xg]
  obtain ⟨i,hi,val⟩ := List.mem_map.mp (wr.1.mem_iff.mpr (by simp : t + 1 ∈ [a,t+1,b-1]))
  exact ⟨hy,voteN_true.mpr ⟨One.overtake cut att
    (fun k hk => wr.2 k (fun e => away k e hk)) (away i hi) (by omega),yes⟩⟩

theorem dark (hx : Feasible c R x) (mass : (W.map x).sum = a + t + b)
    (cut : One.Cut x 3 t u X) (away : ∀ i ∈ W, i ∉ X)
    (wr : Written W x y [a,t,b]) :
    Feasible c R y ∧ ¬ AboveN y 3 u := by
  refine ⟨(s.base hx mass wr).1, ?_⟩
  have same (i) (hi : i ∈ X) : y i = x i := wr.2 i (fun e => away i e hi)
  apply below_top (s := t) cut.nd cut.len
  · rw [List.map_congr_left same,cut.cap]
    exact Int.le_refl _
  · intro k hk
    rw [same k hk]
    exact cut.high k hk
  · intro k hk
    by_cases h : k ∈ W
    · exact s.standard wr.1 k h
    · rw [wr.2 k h]
      exact cut.low _ hk

theorem shifted_cut (cut : One.Cut x 3 t u (g :: D)) (away : ∀ i ∈ W, i ∉ g :: D)
    (xg : x g = t) (wr : Written W x y [a,t+1,b-1])
    (high : ∀ i ∈ D, t + 1 ≤ x i) (hi : i ∈ W) (yi : y i = t + 1) :
    One.Cut y 3 (t+1) (u+1) (i :: D) := by
  have hd := (List.nodup_cons.mp cut.nd).2
  have off (k) (hk : k ∈ D) : y k = x k :=
    wr.2 k (fun e => away k e (List.mem_cons_of_mem _ hk))
  refine ⟨List.nodup_cons.mpr ⟨fun e => away i hi (List.mem_cons_of_mem _ e),hd⟩,
    cut.len, ?_, ?_, ?_⟩
  · have := cut.cap
    rw [List.map_cons,List.sum_cons,xg] at this
    rw [List.map_cons,List.sum_cons,yi,List.map_congr_left off]
    omega
  · intro k hk
    rcases List.mem_cons.mp hk with rfl | h
    · exact Nat.le_of_eq yi.symm
    · rw [off k h]
      exact high k h
  · intro k hk
    by_cases hw : k ∈ W
    · apply perm_bound (t := t+1) wr.1 _ k hw
      intro l hl
      simp at hl
      have := s.sa
      have := s.sb
      omega
    rw [wr.2 k hw]
    by_cases kg : k = g
    · rw [kg,xg]
      omega
    have kd : k ∉ D := fun e => hk (List.mem_cons_of_mem _ e)
    exact Nat.le_trans (cut.low k (by simp [kg,kd])) (Nat.le_succ t)

end Split

#print axioms Split.shift
#print axioms Split.dark
#print axioms Split.shifted_cut

end Transfers.Triple
