import SevenPattern
import SevenSmallFour
namespace Transfers.SevenPattern
open SevenSmall SevenTight

variable {R : Nat} {c x : Row 7} {V : Int} {σ : Col → Col}
variable {p : P} {A : List P}

def slots (a b u d e f g : Col) : Col → Col :=
  fun k => if k = 0 then a else if k = 1 then b else if k = 2 then u else
    if k = 3 then d else if k = 4 then e else if k = 5 then f else g

def layout (σ : Col → Col) := (cols.map σ).Nodup

def Realized (c : Row 7) (R : Nat) (V : Int) (σ : Col → Col)
    (reply : Col → Nat → Nat) (p : P) : Prop :=
  ∃ x, SevenTight.Pass c R V x [σ 0,σ p.1,σ p.2.1] ∧
    (∀ i ∈ [σ 0,σ p.1,σ p.2.1], 2 ≤ x i) ∧
    ∀ k, x (σ k) = reply k (code p k)

theorem layout.injective (ok : layout σ) {i j} (eq : σ i = σ j) : i = j := by
  unfold layout at ok
  have mem : ∀ k : Col, k ∈ cols := by decide
  have aux (L : List Col) (nd : (L.map σ).Nodup) (hi : i ∈ L) (hj : j ∈ L) : i = j := by
    induction L with
    | nil => simp at hi
    | cons t L ih =>
      have pair := List.nodup_cons.mp nd
      rcases List.mem_cons.mp hi with rfl|h
      · rcases List.mem_cons.mp hj with rfl|h
        · rfl
        exact False.elim (pair.1 (List.mem_map.mpr ⟨j,h,eq.symm⟩))
      rcases List.mem_cons.mp hj with rfl|k
      · exact False.elim (pair.1 (List.mem_map.mpr ⟨i,h,eq⟩))
      exact ih pair.2 h k
  exact aux cols ok (mem i) (mem j)

theorem layout.inverse (ok : layout σ) : ∃ τ : Col → Col, ∀ i, σ (τ i) = i := by
  have mem : ∀ k : Col, k ∈ cols := by decide
  have all (i : Col) : ∃ j, σ j = i := by
    have sub : cols.map σ ⊆ cols := fun _ _ => mem _
    have back := Gap.reverse_sub (show (cols.map σ).Nodup from ok) sub (by simp)
    obtain ⟨j,_,eq⟩ := List.mem_map.mp (back (mem i))
    exact ⟨j,eq⟩
  exact ⟨fun i => Classical.choose (all i),fun i => Classical.choose_spec (all i)⟩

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
  obtain ⟨⟨i,hi,bi⟩,q,_,hq,bq⟩ := win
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
  have occupied : σ i ∈ [σ 0,σ p.1,σ p.2.1] := List.mem_map_of_mem (f := σ) hi
  have hole : σ q ∉ [σ 0,σ p.1,σ p.2.1] := by
    intro h
    obtain ⟨j,hj,eqj⟩ := List.mem_map.mp (show σ q ∈ [0,p.1,p.2.1].map σ from h)
    exact bq ((ok.injective eqj) ▸ hj)
  exact out i bi (good.force pos sol occupied (heavy _ occupied) hole (out q hq))

#print axioms blocked
end Transfers.SevenPattern
