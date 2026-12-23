import SevenProbeBlock
namespace Transfers.SevenProbe
open SevenSmall SevenTight
open SevenPattern (Strong slots layout values read)
variable {R : Nat} {c : Row 7} {V : Int}
variable {a b u d e f g : Col}
def splitFan : List P :=
  [⟨0,1,4,1,1,1,true⟩,
   ⟨0,1,5,1,1,1,true⟩,
   ⟨0,1,6,2,1,1,false⟩,
   ⟨0,2,4,1,1,1,true⟩,
   ⟨0,2,5,1,1,1,true⟩,
   ⟨0,2,6,2,1,1,false⟩]
set_option maxRecDepth 16384 in
theorem splitFan_blocks : ∀ a, blocks splitFan a = true := by decide +kernel
#print axioms splitFan_blocks
def dualFan : List P :=
  [⟨0,1,3,1,1,1,true⟩,
   ⟨0,1,4,1,1,1,true⟩,
   ⟨0,1,5,1,1,1,true⟩,
   ⟨0,2,5,1,1,1,true⟩,
   ⟨0,2,3,2,2,2,true⟩,
   ⟨0,2,4,2,2,2,true⟩]
set_option maxRecDepth 16384 in
theorem dualFan_blocks : ∀ a, blocks dualFan a = true := by decide +kernel
#print axioms dualFan_blocks
theorem splitFan_bad {A1 A2 B1 E1 F1 G1 U1 : Nat}
    (ok : layout (slots a b u d e f g)) (pos : ∀ i, 0 < c i)
    (tree : AdaptiveAtMost c R (label c R V) 4)
    (h0 : Strong c R V a b e A1 B1 E1)
    (h1 : Strong c R V a b f A1 B1 F1)
    (h2 : Light c R V a b g A2 B1 G1)
    (h3 : Strong c R V a u e A1 U1 E1)
    (h4 : Strong c R V a u f A1 U1 F1)
    (h5 : Light c R V a u g A2 U1 G1) : False := by
  let x := values A1 B1 U1 0 E1 F1 G1
  let y := values A2 0 0 0 0 0 0
  apply blocked ok pos tree (read x y) _ splitFan_blocks
  intro p hp
  simp only [splitFan,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> apply realize ok x y (by decide)
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
#print axioms splitFan_bad

theorem dualFan_bad {A1 A2 B1 D1 D2 E1 E2 F1 U1 U2 : Nat}
    (ok : layout (slots a b u d e f g)) (pos : ∀ i, 0 < c i)
    (tree : AdaptiveAtMost c R (label c R V) 4)
    (h0 : Strong c R V a b d A1 B1 D1)
    (h1 : Strong c R V a b e A1 B1 E1)
    (h2 : Strong c R V a b f A1 B1 F1)
    (h3 : Strong c R V a u f A1 U1 F1)
    (h4 : Strong c R V a u d A2 U2 D2)
    (h5 : Strong c R V a u e A2 U2 E2) : False := by
  let x := values A1 B1 U1 D1 E1 F1 0
  let y := values A2 0 U2 D2 E2 0 0
  apply blocked ok pos tree (read x y) _ dualFan_blocks
  intro p hp
  simp only [dualFan,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> apply realize ok x y (by decide)
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
#print axioms dualFan_bad

end Transfers.SevenProbe
