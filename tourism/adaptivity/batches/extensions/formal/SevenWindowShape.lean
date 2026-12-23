import SevenWindowRows
namespace Transfers.SevenTight
open SevenPattern SevenSmall
variable {R : Nat} {c : Row 7} {V : Int} {i j k l : Col}

theorem Window.degree (g : Window c R V)
    (lay : layout (slots i j k l 4 5 6))
    (hi : i ∈ four) (hj : j ∈ four) (hk : k ∈ four) (hl : l ∈ four)
    (big : outer c R i) (fit : close c R i j) (fit' : close c R i k) : False := by
  have nd : [i,j,k,l,4,5,6].Nodup := lay
  simp at nd
  have ij := nd.1.1
  have ik := nd.1.2.1
  have il := nd.1.2.2.1
  have jl := nd.2.1.2.1
  have kl := nd.2.2.1.1
  have ic := (by decide : four ⊆ core) hi
  have lc := (by decide : four ⊆ core) hl
  have h1 := g.reserve hi hj ij big fit (Or.inl rfl)
  have h2 := g.reserve hi hj ij big fit (Or.inr rfl)
  have h3 := g.reserve hi hk ik big fit' (Or.inl rfl)
  have h4 := g.reserve hi hk ik big fit' (Or.inr rfl)
  rcases g.split ic lc il with h|h
  · exact grid_bad lay g.pos g.tree h1 h2 h3 h4
      (g.reserve hi hl il big h (.inl rfl)) (g.reserve hi hl il big h (.inr rfl))
  have := g.pos l
  unfold close at fit fit'
  exact fork_bad lay g.pos g.tree h1 h2 h3 h4
    (g.full (by simp [ij,il,jl]) ic lc h (by omega))
    (g.full (by simp [ik,il,kl]) ic lc h (by omega))

theorem Window.shape (g : Window c R V) :
    c 0+c 2+c 5 < R ∨ (R ≤ c 0+c 4+1 ∧ c 1+c 2+c 5 < R) := by
  have h := g.first
  have cap := g.cap
  have near : close c R 0 1 := by unfold close; omega
  have lower := g.tail g.low
  simp only [ite_eq_right (by decide : (4 : Nat) ≠ 3)] at lower
  have m0 := g.desc 0 1 (by decide)
  have m1 := g.desc 1 2 (by decide)
  have m2 := g.desc 2 3 (by decide)
  have m3 := g.desc 3 4 (by decide)
  rcases g.split (i:=0) (j:=4) (by decide) (by decide) (by decide) with top|top
  · right
    refine ⟨top,?_⟩
    rcases g.split (i:=1) (j:=4) (by decide) (by decide) (by decide) with second|second
    · unfold close at second
      exact False.elim (g.degree (i:=3) (j:=0) (k:=1) (l:=2) (by unfold layout; decide)
        (by decide) (by decide) (by decide) (by decide)
        lower (by unfold close; omega) (by unfold close; omega))
    rcases g.split (i:=1) (j:=2) (by decide) (by decide) (by decide) with edge|far
    · exact False.elim (g.degree (i:=1) (j:=0) (k:=2) (l:=3) (by unfold layout; decide)
        (by decide) (by decide) (by decide) (by decide)
        second (by unfold close at near ⊢; omega) edge)
    exact far
  left
  rcases g.split (i:=0) (j:=2) (by decide) (by decide) (by decide) with edge|far
  · exact False.elim (g.degree (i:=0) (j:=1) (k:=2) (l:=3) (by unfold layout; decide)
      (by decide) (by decide) (by decide) (by decide) top near edge)
  exact far

#print axioms Window.degree
#print axioms Window.shape
end Transfers.SevenTight
