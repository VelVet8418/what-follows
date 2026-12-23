import SevenSpecial
namespace Transfers.SevenSpecial
open SevenProbe (P code)
open SevenSmall SevenTight
open SevenPattern (layout slots values read Strong)
variable {R : Nat} {c : Row 7} {V : Int} {σ : Col → Col}
variable {p : P} {A : List P}

def Realized (c : Row 7) (R : Nat) (V : Int) (σ : Col → Col)
    (reply : Col → Nat → Nat) (p : P) : Prop :=
  ∃ x, SevenTight.Pass c R V x [σ p.a,σ p.b,σ p.u] ∧
    (∀ i ∈ [p.a,p.b,p.u], ∀ q, (i ≠ p.u ∨ p.strong = true ∨ q ∈ [0,1,2,3,4]) → 2 ≤ x (σ i) ∨ (∀ t : Tree 7, t.Solves c R (label c R V) → σ q ∉ [σ p.a,σ p.b,σ p.u] → σ q ∉ t.path x → σ i ∈ t.path x)) ∧
    ∀ k, x (σ k) = reply k (code p k)

theorem blocked (ok : layout σ) (pos : ∀ i, 0 < c i)
    (tree : AdaptiveAtMost c R (label c R V) 4)
    (reply : Col → Nat → Nat)
    (real : ∀ p ∈ A, Realized c R V σ reply p)
    (test : ∀ a, blocks A a = true) : False := by
  obtain ⟨t,sol,dep⟩ := tree
  obtain ⟨τ,inv⟩ := ok.inverse
  let a := τ (ask t)
  have all := test a
  have mem : ∀ i : Col, i ∈ cols := by decide
  simp only [blocks,List.all_eq_true,List.any_eq_true,List.mem_filter,beq_iff_eq] at all
  obtain ⟨v,_,first⟩ := all
  let s := follow t (reply a v)
  let b := τ (ask s)
  obtain ⟨w,_,second⟩ := first b (mem _)
  let u := follow s (reply b w)
  let k := τ (ask u)
  obtain ⟨z,_,third'⟩ := second k (mem _)
  let f := follow u (reply k z)
  let l := τ (ask f)
  obtain ⟨p,⟨⟨⟨hp,ha⟩,hb⟩,hk⟩,win⟩ := third' l (mem _)
  obtain ⟨x,good,heavy,eq⟩ := real p hp
  simp only [live,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] at win
  obtain ⟨i,hi,bi,q,_,⟨hq,bq⟩,can⟩ := win
  have ra : x (ask t) = reply a v := by rw [← ha,← eq,show σ a = ask t from inv _]
  have rb : x (ask s) = reply b w := by rw [← hb,← eq,show σ b = ask s from inv _]
  have rk : x (ask u) = reply k z := by rw [← hk,← eq,show σ k = ask u from inv _]
  obtain ⟨d1,m1⟩ := step t _ _ ra 3 (dep _ good.feasible)
  obtain ⟨d2,m2⟩ := step s _ _ rb 2 d1
  obtain ⟨d3,m3⟩ := step u _ _ rk 1 d2
  obtain ⟨d4,m4⟩ := step f x _ rfl 0 d3
  have empty := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero d4)
  rw [empty] at m4
  have sub : t.path x ⊆ [ask t,ask s,ask u,ask f] :=
    List.Subset.trans m1 (List.cons_subset_cons _ (List.Subset.trans m2
      (List.cons_subset_cons _ (List.Subset.trans m3 (List.cons_subset_cons _ m4)))))
  have out (r) (miss : r ∉ [a,b,k,l]) : σ r ∉ t.path x := by
    intro h
    have e := sub h
    rw [← inv (ask t),← inv (ask s),← inv (ask u),← inv (ask f)] at e
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with h|h|h|h
    · exact miss (List.mem_cons.mpr (.inl (ok.injective h)))
    · exact miss (by rw [show r=b from ok.injective h]; simp)
    · exact miss (by rw [show r=k from ok.injective h]; simp)
    exact miss (by rw [show r=l from ok.injective h]; simp)
  have occupied : σ i ∈ [σ p.a,σ p.b,σ p.u] := List.mem_map_of_mem (f := σ) hi
  have hole : σ q ∉ [σ p.a,σ p.b,σ p.u] := by
    intro h
    obtain ⟨j,hj,eqj⟩ := List.mem_map.mp (show σ q ∈ [p.a,p.b,p.u].map σ from h)
    exact bq ((ok.injective eqj) ▸ hj)
  rcases heavy i hi q can with big|force
  · exact out i bi (good.force pos sol occupied big hole (out q hq))
  exact out i bi (force t sol hole (out q hq))

#print axioms blocked


def Light (c : Row 7) (R : Nat) (V : Int) (a b u : Col) (A B C : Nat) : Prop :=
  ∃ x, SevenTight.Pass c R V x [a,b,u] ∧ 2 ≤ x a ∧ 2 ≤ x b ∧
    (∀ q ∈ core, ∀ t : Tree 7, t.Solves c R (label c R V) →
      q ∉ [a,b,u] → q ∉ t.path x → u ∈ t.path x) ∧
    x a = A ∧ x b = B ∧ x u = C

theorem realize (ok : layout σ) (x y : Row 7)
    (inside : ∀ q ∈ [0,1,2,3,4], σ q ∈ core)
    (h : (if p.strong then Strong else Light) c R V (σ p.a) (σ p.b) (σ p.u)
      (read x y p.a (code p p.a)) (read x y p.b (code p p.b)) (read x y p.u (code p p.u))) :
    Realized c R V σ (read x y) p := by
  have aux : ∃ z, SevenTight.Pass c R V z [σ p.a,σ p.b,σ p.u] ∧
      (∀ i ∈ [p.a,p.b,p.u], ∀ q, (i ≠ p.u ∨ p.strong = true ∨ q ∈ [0,1,2,3,4]) → 2 ≤ z (σ i) ∨ (∀ t : Tree 7, t.Solves c R (label c R V) → σ q ∉ [σ p.a,σ p.b,σ p.u] → σ q ∉ t.path z → σ i ∈ t.path z)) ∧
      z (σ p.a) = read x y p.a (code p p.a) ∧ z (σ p.b) = read x y p.b (code p p.b) ∧
      z (σ p.u) = read x y p.u (code p p.u) := by
    split at h
    · obtain ⟨z,pass,heavy,eq⟩ := h
      exact ⟨z,pass,fun i hi _ _ => .inl (heavy _ (List.mem_map_of_mem (f:=σ) hi)),eq⟩
    · rename_i no
      obtain ⟨z,pass,a,b,force,eq⟩ := h
      refine ⟨z,pass,?_,eq⟩
      intro i hi q can
      simp at hi
      rcases hi with rfl|rfl|rfl
      · exact .inl a
      · exact .inl b
      exact .inr (force _ (inside q ((can.resolve_left (by simp)).resolve_left no)))
  obtain ⟨z,pass,heavy,h0,h1,h2⟩ := aux
  refine ⟨z,pass,heavy,?_⟩
  intro k
  by_cases a : k = p.a
  · rw [a]; exact h0
  by_cases b : k = p.b
  · rw [b]; exact h1
  by_cases d : k = p.u
  · rw [d]; exact h2
  have miss : σ k ∉ [σ p.a,σ p.b,σ p.u] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨fun h => a (ok.injective h),fun h => b (ok.injective h),fun h => d (ok.injective h)⟩
  simp [pass.off _ miss,code,a,b,d,SevenPattern.read]


variable {a b u d e f g : Col}
theorem corner_bad {A1 B1 B2 D1 D2 E1 E2 F1 F2 G1 U1 U2 : Nat}
    (ok : layout (slots a b u d e f g)) (pos : ∀ i, 0 < c i)
    (tree : AdaptiveAtMost c R (label c R V) 4)
    (inside : ∀ q ∈ [0,1,2,3,4], slots a b u d e f g q ∈ core)
    (h0 : Strong c R V d b e D2 B2 E1)
    (h1 : Strong c R V b d f B1 D1 F2)
    (h2 : Strong c R V a u e A1 U2 E1)
    (h3 : Light c R V a u f A1 U1 F1)
    (h4 : Light c R V a u g A1 U1 G1)
    (h5 : Strong c R V b a e B1 A1 E2)
    (h6 : Strong c R V b a f B1 A1 F2) : False := by
  let x := values A1 B1 U1 D1 E1 F1 G1
  let y := values 0 B2 U2 D2 E2 F2 0
  apply blocked ok pos tree (read x y) _ corner_blocks
  intro p hp
  simp only [corner,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply realize ok x y inside
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
#print axioms corner_bad

end Transfers.SevenSpecial
