import TotalZero
import TotalWitness
import BatchFamily
import BatchSharp

/-!
# A sharp two-batch bound with the first threshold at the row total

For rank two against rank k, at most k/2 extra columns are needed.
Integer division rounds down. The second cap is arbitrary. The
attaining construction works at every size m ≥ 2k + 1.
-/
namespace Transfers.ExactTotal

variable {m R k D B n : Nat} {c : Row m} {v : Int}

theorem Game.upper (g : Game m) : TwoBatchAtMost g.c g.R g.vote (g.D + g.k/2) := by
  by_cases shallow : g.D ≤ g.k/2 + 1
  · exact Game.zero_path shallow
  have deep : g.k/2 + 2 ≤ g.D := by omega
  by_cases yes : ∃ x, g.Good x
  · obtain ⟨x,good⟩ := yes
    obtain ⟨d⟩ := core_exists good
    by_cases tiny : g.R ≤ 2
    · exact d.ask_none deep (.inl tiny)
    by_cases heavy : ∃ i, i ∈ d.tail 2
    · by_cases tight : d.s = 0 ∧ ∃ i, i ∈ d.tail (g.R-1)
      · exact d.tight (by omega) tight.1 tight.2
      have regular (i) (hi : i ∈ d.tail (g.R-1)) : 1 ≤ d.s :=
        Nat.zero_lt_of_ne_zero fun zero => tight ⟨zero,i,hi⟩
      by_cases three : g.R = 3
      · obtain ⟨i,hi⟩ := heavy
        exact d.three three ⟨i,hi⟩ (regular i (by rw [three]; exact hi))
      obtain ⟨w⟩ := cut_exists d deep (by omega)
      exact w.strategy regular
    exact d.ask_none deep (.inr heavy)
  exact Game.plan [] (by simp) fun x h => False.elim (yes ⟨x,h⟩)

/-- No condition on the second threshold or on the order of columns.
The integer cap R-1 expresses the inclusive threshold R. -/
theorem from_adaptive (pos : ∀ i, 0 < c i) (rank : 2 ≤ k) (room : k < m)
    (ok : AdaptiveAtMost c R (voteN c 2 k (↑R - 1) v) D) :
    TwoBatchAtMost c R (voteN c 2 k (↑R - 1) v) (D + k/2) := by
  by_cases short : D + 3 ≤ m
  · exact Game.upper ⟨c,R,k,v,D,pos,rank,room,short,ok⟩
  exact ask_all_but_one (by omega) (by omega)

theorem gap (pos : ∀ i, 0 < c i) (rank : 2 ≤ k) (room : k < m)
    (ha : AdaptiveMinimum c R (voteN c 2 k (↑R - 1) v) D)
    (hb : TwoBatchMinimum c R (voteN c 2 k (↑R - 1) v) B) :
    D ≤ B ∧ B ≤ D + k/2 :=
  ⟨ha.2 _ (adaptive_of_two_batch hb.1),hb.2 _ (from_adaptive pos rank room ha.1)⟩

/-- The same guarantee when it is the second row that must collect
its entire total in two positions. -/
theorem gap_reversed (pos : ∀ i, 0 < c i) (rank : 2 ≤ k) (room : k < m)
    (bound : R ≤ total c)
    (ha : AdaptiveMinimum c R (voteN c k 2 v (↑(total c - R) - 1)) D)
    (hb : TwoBatchMinimum c R (voteN c k 2 v (↑(total c - R) - 1)) B) :
    D ≤ B ∧ B ≤ D + k/2 := by
  have hf := fixed_list_minimum (R := R) (f := voteN c k 2 v (↑(total c - R) - 1)) pos
  have ra := (reverse_minima bound hf ha).2
  have rb := reverse_two_batch_minimum (Nat.add_sub_of_le bound) hb
  exact gap pos rank room ra rb

/-- For k = 2 use the five-column construction and its extensions.
For k ≥ 3 use the shortened family with t = k - k/2. -/
theorem attain (rank : 2 ≤ k) (room : 2*k + 1 ≤ m) :
    ∃ (c : Row m) (R : Nat) (v : Int), (∀ i, 0 < c i) ∧ 0 < R ∧ R < total c ∧
      Gates.Exact c R (voteN c 2 k (↑R - 1) v) (List.finRange m)
        (m-k) (m-k+k/2) (m-k+k/2) := by
  by_cases two : k = 2
  · subst k
    obtain ⟨q,rfl⟩ : ∃ q, m = q + 4 := ⟨m - 4,by omega⟩
    obtain ⟨pos,cap,ha,hb,hf,_,_,hp⟩ := sharp_two_batches q (by omega)
    refine ⟨BatchSharp.columns q,5,5,pos,by decide,cap,?_⟩
    rw [voteN_two,show q + 4 - 2 + 2/2 = q + 3 by omega,show q + 4 - 2 = q + 2 by omega]
    exact ⟨ha,hb,hf,hp _ (.refl _)⟩
  obtain ⟨c,_,pos,cap,proof⟩ := realize (k := k) (a := k/2) (by omega) (by omega) (by omega) room
  refine ⟨c,8,Int.ofNat (threshold k (k/2)) - 1,pos,by decide,cap,?_⟩
  exact proof

/-- Least allowance over all admissible instances at each sufficiently
large dimension. This is a sufficient size for attainment. -/
theorem sharp (rank : 2 ≤ k) (room : 2*k + 1 ≤ m) :
    (∀ c : Row m, (∀ i, 0 < c i) → ∀ R, 0 < R → R < total c →
      ∀ (v : Int) (D B : Nat), AdaptiveMinimum c R (voteN c 2 k (↑R - 1) v) D →
        TwoBatchMinimum c R (voteN c 2 k (↑R - 1) v) B → B - D ≤ n) ↔
      k/2 ≤ n := by
  constructor
  · intro all
    obtain ⟨c,R,v,pos,positive,capacity,ha,hb,_⟩ := attain rank room
    have bound := all c pos R positive capacity v _ _ ha hb
    omega
  intro large c pos R _ _ v D B ha hb
  have := (gap pos rank (by omega) ha hb).2
  omega

#print axioms from_adaptive
#print axioms gap
#print axioms gap_reversed
#print axioms attain
#print axioms sharp

end Transfers.ExactTotal
