import SevenBlock
namespace Transfers.SevenPattern
open SevenSmall SevenTight
variable {R : Nat} {c x : Row 7} {V : Int} {σ : Col → Col} {p : P}
variable {a b u d e f g : Col} {A B C D E F G : Nat}

def Strong (c : Row 7) (R : Nat) (V : Int) (a b u : Col) (A B C : Nat) : Prop :=
  ∃ x, SevenTight.Pass c R V x [a,b,u] ∧ (∀ i ∈ [a,b,u], 2 ≤ x i) ∧
    x a = A ∧ x b = B ∧ x u = C

def read (x y : Row 7) (i : Col) (v : Nat) :=
  if v = 0 then 0 else if v = 1 then x i else y i

def values (a b u d e f g : Nat) : Row 7 :=
  fun k => if k = 0 then a else if k = 1 then b else if k = 2 then u else
    if k = 3 then d else if k = 4 then e else if k = 5 then f else g

theorem realize (ok : layout σ) (x y : Row 7)
    (h : Strong c R V (σ 0) (σ p.1) (σ p.2.1)
      (read x y 0 (code p 0)) (read x y p.1 (code p p.1)) (read x y p.2.1 (code p p.2.1))) :
    Realized c R V σ (read x y) p := by
  obtain ⟨z,pass,heavy,h0,h1,h2⟩ := h
  refine ⟨z,pass,heavy,?_⟩
  intro k
  by_cases a : k = 0
  · rw [a]; exact h0
  by_cases b : k = p.1
  · rw [b]; exact h1
  by_cases d : k = p.2.1
  · rw [d]; exact h2
  have miss : σ k ∉ [σ 0,σ p.1,σ p.2.1] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨fun h => a (ok.injective h),fun h => b (ok.injective h),fun h => d (ok.injective h)⟩
  simp [pass.off _ miss,code,a,b,d,read]

theorem grid_bad (ok : layout (slots a b u d e f g)) (pos : ∀ i, 0 < c i)
    (tree : AdaptiveAtMost c R (label c R V) 4)
    (h1 : Strong c R V a b e A B E) (h2 : Strong c R V a b f A B F)
    (h3 : Strong c R V a u e A C E) (h4 : Strong c R V a u f A C F)
    (h5 : Strong c R V a d e A D E) (h6 : Strong c R V a d f A D F) : False := by
  let x := values A B C D E F 0
  apply blocked ok pos tree (read x x) _ grid_blocks
  intro p hp
  simp only [grid,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> apply realize ok x x
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  exact h6

theorem fork_bad {T U : Nat}
    (ok : layout (slots a b u d e f g)) (pos : ∀ i, 0 < c i)
    (tree : AdaptiveAtMost c R (label c R V) 4)
    (h1 : Strong c R V a b e A B E) (h2 : Strong c R V a b f A B F)
    (h3 : Strong c R V a u e A C E) (h4 : Strong c R V a u f A C F)
    (h5 : Strong c R V a b d A T D) (h6 : Strong c R V a u d A U D) : False := by
  let x := values A B C D E F 0
  let y := values 0 T U 0 0 0 0
  apply blocked ok pos tree (read x y) _ fork_blocks
  intro p hp
  simp only [fork,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> apply realize ok x y
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  exact h6

theorem mobile_bad {T U : Nat}
    (ok : layout (slots a b u d e f g)) (pos : ∀ i, 0 < c i)
    (tree : AdaptiveAtMost c R (label c R V) 4)
    (h1 : Strong c R V a b u A B C) (h2 : Strong c R V a b d A B D)
    (h3 : Strong c R V a b e A B E)
    (h4 : Strong c R V a b g T U G ∨ Strong c R V a f g T U G) : False := by
  let x := values A B C D E 0 G
  let y := values T U 0 0 0 U 0
  rcases h4 with h|h
  · apply blocked ok pos tree (read x y) _ mobile_one
    intro p hp
    simp only [mobile,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> apply realize ok x y
    · exact h1
    · exact h2
    · exact h3
    exact h
  apply blocked ok pos tree (read x y) _ mobile_five
  intro p hp
  simp only [mobile,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl <;> apply realize ok x y
  · exact h1
  · exact h2
  · exact h3
  exact h

#print axioms grid_bad
#print axioms fork_bad
#print axioms mobile_bad
end Transfers.SevenPattern
