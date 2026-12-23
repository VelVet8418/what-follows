import RouteBoard

/-!
# Two peak entries at the full first-row total

A passing row is concentrated on at most two positions. Work in the
range in which at least three positions are unasked on every path.
The last two possible depths will be dealt with by a fixed list.
-/
namespace Transfers.ExactTotal

variable {m : Nat}

structure Game (m : Nat) where
  c : Row m
  R : Nat
  k : Nat
  v : Int
  D : Nat
  pos : ∀ i, 0 < c i
  rank : 2 ≤ k
  room : k < m
  short : D + 3 ≤ m
  ok : AdaptiveAtMost c R (voteN c 2 k (↑R - 1) v) D

def pair (i : Fin m) (a : Nat) (j : Fin m) (b : Nat) : Row m :=
  fun l => if l = i then a else if l = j then b else 0

variable {i j l : Fin m} {a b : Nat} {x y : Row m}

@[simp] theorem left : pair i a j b i = a := by simp [pair]

theorem right (ne : i ≠ j) : pair i a j b j = b := by simp [pair,ne.symm]

theorem off (hi : l ≠ i) (hj : l ≠ j) : pair i a j b l = 0 := by simp [pair,hi,hj]

theorem pair_swap (ne : i ≠ j) (a b : Nat) : pair i a j b = pair j b i a := by
  funext l
  by_cases eq : l = i
  · rw [eq,left,right ne.symm]
  by_cases hj : l = j
  · rw [hj,right ne,left]
  rw [off eq hj,off hj eq]

theorem pair_le (x : Row m) (ne : i ≠ j) : x i + x j ≤ total x := by
  simpa using Batch.subtotal_le (E := [i,j]) (by simp [ne]) x

theorem cell_le (x : Row m) (i : Fin m) : x i ≤ total x := by
  simpa using Batch.subtotal_le (E := [i]) (by simp) x

theorem unique_pair (ne : i ≠ j) (sum : total x ≤ x i + x j) :
    x = pair i (x i) j (x j) := by
  funext l
  by_cases hi : l = i
  · rw [hi,left]
  by_cases hj : l = j
  · rw [hj,right ne]
  rw [off hi hj]
  exact Gap.outside_zero (U := [i,j]) (by simp [ne]) (by simpa using sum) (by simp [hi,hj])

theorem unique_one (sum : total x ≤ x i) : ∀ l, l ≠ i → x l = 0 := by
  intro l ne
  have := pair_le x ne
  omega

theorem pair_sum (ne : i ≠ j) (a b : Nat) : total (pair i a j b) = a + b := by
  rw [Batch.total_supported (E := [i,j]) (by simp [ne]) (by
    intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hl
    exact off hl.1 hl.2)]
  simp [right ne]

theorem same_pair (ne : i ≠ j) (eq : total x = total y) (full : total x ≤ x i + x j)
    (hi : x i = y i) (hj : x j = y j) : x = y := by
  calc
    x = pair i (x i) j (x j) := unique_pair ne full
    _ = pair i (y i) j (y j) := by rw [hi,hj]
    _ = y := (unique_pair ne (by omega)).symm

theorem same_one (eq : total x = total y) (full : total x ≤ x i)
    (hi : x i = y i) : x = y := by
  funext l
  by_cases e : l = i
  · exact e.symm ▸ hi
  rw [unique_one full _ e,unique_one (x := y) (i := i) (by omega) _ e]

namespace Game

variable {g : Game m} {z : Row m} {I Q : List (Fin m)}

noncomputable def vote (g : Game m) := voteN g.c 2 g.k (↑g.R - 1) g.v
abbrev OK (g : Game m) (x : Row m) := Feasible g.c g.R x
abbrev Yes (g : Game m) (x : Row m) := g.vote x = true

structure Good (g : Game m) (x : Row m) : Prop where
  ok : g.OK x
  yes : g.Yes x

/-- If a passing row has a nonzero entry at i, the balance is either
zero or at a unique second position j. -/
theorem Good.support (h : g.Good x) (pos : 0 < x i) (lt : x i < g.R) :
    ∃ j, i ≠ j ∧ 0 < x j ∧ x i + x j = g.R ∧ x = pair i (x i) j (x j) := by
  obtain ⟨s,t,ne,high⟩ := (above_two_iff _ _).mp (voteN_true.mp h.yes).1
  have mass := h.ok.2
  have bound := pair_le x ne
  have names : i = s ∨ i = t := by
    by_cases a : i = s
    · exact .inl a
    by_cases b : i = t
    · exact .inr b
    have drop : x i = 0 := by
      have u := congrFun (unique_pair (x := x) ne (by omega)) i
      rwa [off a b] at u
    omega
  rcases names with rfl | rfl
  · exact ⟨t,ne,by omega,by omega,unique_pair ne (by omega)⟩
  exact ⟨s,ne.symm,by omega,by omega,unique_pair ne.symm (by omega)⟩

theorem Good.two (h : g.Good x) (ne : i ≠ j) (hi : 0 < x i) (hj : 0 < x j) :
    x i + x j = g.R := by
  have := pair_le x ne
  have := h.ok.2
  obtain ⟨l,_,_,sum,eq⟩ := h.support hi (by omega)
  by_cases e : j = l
  · rwa [e]
  have atj := congrFun eq j
  rw [off ne.symm e] at atj
  omega

theorem pair_ok (ne : i ≠ j) (sum : a + b = g.R) (hi : a ≤ g.c i) (hj : b ≤ g.c j) :
    g.OK (pair i a j b) := by
  refine ⟨?_,(pair_sum ne a b).trans sum⟩
  intro l
  by_cases li : l = i
  · rw [li,left]; exact hi
  by_cases lj : l = j
  · rw [lj,right ne]; exact hj
  rw [off li lj]
  omega

theorem pair_yes (ne : i ≠ j) (sum : a + b = g.R)
    (test : AboveN (other g.c (pair i a j b)) g.k g.v) :
    g.Yes (pair i a j b) := by
  refine voteN_true.mpr ⟨(above_two_iff _ _).mpr ⟨i,j,ne,?_⟩,test⟩
  rw [left,right ne]
  omega

/-- Only the implication from a passing input has to be checked. -/
def Works (g : Game m) (I Q : List (Fin m)) (x : Row m) : Prop :=
  ∀ y z, g.Good y → g.OK z → Agree I y x → Agree I z x → Agree Q y z → g.Yes z

def Finish (g : Game m) (I : List (Fin m)) (x : Row m) : Prop :=
  ∃ Q, I.length + Q.length ≤ g.D + g.k/2 ∧ g.Works I Q x

theorem plan (I : List (Fin m)) (fits : I.length ≤ g.D + g.k/2)
    (finish : ∀ x, g.Good x → g.Finish I x) :
    TwoBatchAtMost g.c g.R g.vote (g.D + g.k/2) := by
  apply two_batch_iff.mpr
  refine ⟨I,?_⟩
  intro w hw
  by_cases pass : ∃ x, g.Good x ∧ Agree I x w
  · obtain ⟨x,hx,matchx⟩ := pass
    obtain ⟨Q,len,work⟩ := finish x hx
    refine ⟨Q,len,?_⟩
    intro y z hy hz ay az agree
    have a : Agree I y x := fun i hi => (ay i hi).trans (matchx i hi).symm
    have b : Agree I z x := fun i hi => (az i hi).trans (matchx i hi).symm
    exact Bool.eq_iff_iff.mpr ⟨fun h => work y z ⟨hy,h⟩ hz a b agree,
      fun h => work z y ⟨hz,h⟩ hy b a (fun i hi => (agree i hi).symm)⟩
  refine ⟨[],by simpa using fits,?_⟩
  intro y z hy hz ay az _
  exact Bool.eq_iff_iff.mpr ⟨fun h => False.elim (pass ⟨y,⟨hy,h⟩,ay⟩),
    fun h => False.elim (pass ⟨z,⟨hz,h⟩,az⟩)⟩

theorem close (fits : I.length ≤ g.D + g.k/2) (h : g.Good x)
    (unique : ∀ y, g.OK y → Agree I y x → x = y) : g.Finish I x := by
  refine ⟨[],by simpa using fits,?_⟩
  intro _ z _ hz _ az _
  rw [← unique z hz az]
  exact h.yes

theorem close_one (fits : I.length ≤ g.D + g.k/2) (h : g.Good x)
    (hi : i ∈ I) (full : x i = g.R) : g.Finish I x := by
  apply close fits h
  intro y hy same
  exact same_one (h.ok.2.trans hy.2.symm) (Nat.le_of_eq (h.ok.2.trans full.symm)) (same i hi).symm

theorem close_two (fits : I.length ≤ g.D + g.k/2) (h : g.Good x)
    (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j) (full : x i + x j = g.R) : g.Finish I x := by
  apply close fits h
  intro y hy same
  exact same_pair ne (h.ok.2.trans hy.2.symm) (Nat.le_of_eq (h.ok.2.trans full.symm))
    (same i hi).symm (same j hj).symm

#print axioms Good.support
#print axioms plan

end Game
end Transfers.ExactTotal
