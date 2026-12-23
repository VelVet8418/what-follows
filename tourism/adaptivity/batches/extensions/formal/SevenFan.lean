import SevenStrong
namespace Transfers.SevenPattern
open SevenSmall SevenTight
def fan : List P :=
  [(1,4,false),(1,5,false),(2,4,false),(2,5,false),(1,6,false),(2,6,false)]
set_option maxRecDepth 8192 in
theorem fan_blocks : ∀ a, blocks fan a = true := by decide +kernel

theorem fan_bad {R A B C T E F G : Nat} {V : Int} {c : Row 7}
    {a b u d e f g : Col}
    (ok : layout (slots a b u d e f g)) (pos : ∀ i, 0 < c i)
    (tree : AdaptiveAtMost c R (label c R V) 4)
    (h1 : Strong c R V a b e A B E) (h2 : Strong c R V a b f A B F)
    (h3 : Strong c R V a u e A C E) (h4 : Strong c R V a u f A C F)
    (h5 : Strong c R V a b g T B G) (h6 : Strong c R V a u g T C G) : False := by
  let x := values A B C 0 E F G
  let y := values T 0 0 0 0 0 0
  apply blocked ok pos tree (read x y) _ fan_blocks
  intro p hp
  simp only [fan,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> apply realize ok x y
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  exact h6
#print axioms fan_bad
end Transfers.SevenPattern
