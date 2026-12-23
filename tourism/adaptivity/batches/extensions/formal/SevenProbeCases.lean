import SevenProbeBlock
namespace Transfers.SevenProbe
open SevenSmall SevenTight
open SevenPattern (Strong slots layout values read)
variable {R : Nat} {c : Row 7} {V : Int}
variable {a b u d e f g : Col}

theorem star_bad {A1 A2 B1 D1 F1 G1 U1 : Nat}
    (ok : layout (slots a b u d e f g)) (pos : ∀ i, 0 < c i)
    (tree : AdaptiveAtMost c R (label c R V) 4)
    (h0 : Strong c R V a b f A1 B1 F1)
    (h1 : Light c R V a b g A2 B1 G1)
    (h2 : Strong c R V a u f A1 U1 F1)
    (h3 : Light c R V a u g A2 U1 G1)
    (h4 : Strong c R V a d f A1 D1 F1)
    (h5 : Light c R V a d g A2 D1 G1) : False := by
  let x := values A1 B1 U1 D1 0 F1 G1
  let y := values A2 0 0 0 0 0 0
  apply blocked ok pos tree (read x y) _ star_blocks
  intro p hp
  simp only [star,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> apply realize ok x y (by decide)
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
#print axioms star_bad

theorem path_bad {A2 B1 B2 D2 F1 G1 U1 U2 : Nat}
    (ok : layout (slots a b u d e f g)) (pos : ∀ i, 0 < c i)
    (tree : AdaptiveAtMost c R (label c R V) 4)
    (h0 : Strong c R V b a f B1 A2 F1)
    (h1 : Strong c R V b a g B1 A2 G1)
    (h2 : Strong c R V b u f B1 U2 F1)
    (h3 : Strong c R V b u g B1 U2 G1)
    (h4 : Strong c R V u b f U1 B2 F1)
    (h5 : Strong c R V u b g U1 B2 G1)
    (h6 : Strong c R V u d f U1 D2 F1)
    (h7 : Strong c R V u d g U1 D2 G1) : False := by
  let x := values 0 B1 U1 0 0 F1 G1
  let y := values A2 B2 U2 D2 0 0 0
  apply blocked ok pos tree (read x y) _ path_blocks
  intro p hp
  simp only [path,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply realize ok x y (by decide)
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
#print axioms path_bad

theorem cross_bad {A1 B1 D1 D2 E1 E2 G1 U1 U2 : Nat}
    (ok : layout (slots a b u d e f g)) (pos : ∀ i, 0 < c i)
    (tree : AdaptiveAtMost c R (label c R V) 4)
    (h0 : Strong c R V a u b A1 U1 B1)
    (h1 : Strong c R V a d b A1 D1 B1)
    (h2 : Strong c R V a e b A1 E1 B1)
    (h3 : Light c R V a u g A1 U2 G1)
    (h4 : Light c R V a d g A1 D2 G1)
    (h5 : Light c R V b e g B1 E2 G1) : False := by
  let x := values A1 B1 U1 D1 E1 0 G1
  let y := values 0 0 U2 D2 E2 0 0
  apply blocked ok pos tree (read x y) _ cross_blocks
  intro p hp
  simp only [cross,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> apply realize ok x y (by decide)
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
#print axioms cross_bad

theorem extra_bad {A1 B1 D1 F1 G1 U1 : Nat}
    (ok : layout (slots a b u d e f g)) (pos : ∀ i, 0 < c i)
    (tree : AdaptiveAtMost c R (label c R V) 4)
    (h0 : Strong c R V a b f A1 B1 F1)
    (h1 : Strong c R V a b g A1 B1 G1)
    (h2 : Strong c R V a u f A1 U1 F1)
    (h3 : Strong c R V a u g A1 U1 G1)
    (h4 : Strong c R V a b d A1 B1 D1) : False := by
  let x := values A1 B1 U1 D1 0 F1 G1
  let y := values 0 0 0 0 0 0 0
  apply blocked ok pos tree (read x y) _ extra_blocks
  intro p hp
  simp only [extra,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl <;> apply realize ok x y (by decide)
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
#print axioms extra_bad

end Transfers.SevenProbe
