import TriOriginGap

/-!
# Reducing a witness meeting C

Leave the entries of C fixed and grant every other position its whole
capacity. A witness using C can be improved until every member lies in
W or has a positive second-row value in C. Replacing a zero from C
raises the sum above the entire capacity of W.
-/

namespace Transfers.Triple.Origin

variable {m R d t q k : Nat} {c z x y w r α : Row m} {u v : Int}
  {E L A B C D W M Y U V G F Q P X : List (Fin m)} {p i j a b g h : Fin m} {S : List Nat}

def best (c z : Row m) (C : List (Fin m)) (i : Fin m) :=
  if i ∈ C then other c z i else c i

variable (o : Origin c R d u v E p L z j A C D B W α t)
include o

theorem weighted (hw : i ∈ W) : best c z C i = c i := by simp [best, o.wc hw]

private theorem improve (nd : Y.Nodup) (len : Y.length = 3)
    (sum : v < (↑(Y.map (best c z C)).sum : Int))
    (uses : (∃ a ∈ C, a ∈ Y) ∨ (W.map c).sum < (Y.map (best c z C)).sum)
    (n : Nat) (enough : (rest Y W).length ≤ n) :
    ∃ V : List (Fin m), V.Nodup ∧ V.length = 3 ∧ v < (↑(V.map (best c z C)).sum : Int) ∧
      (∃ a ∈ C, a ∈ V) ∧ ∀ i ∈ V, i ∈ W ∨ i ∈ C ∧ 0 < other c z i := by
  induction n generalizing Y with
  | zero =>
    have sub : Y ⊆ W := by
      intro i hi
      apply Decidable.byContradiction
      intro miss
      have := List.length_pos_of_mem (mem_rest.mpr ⟨hi,miss⟩)
      omega
    have perm := perm_subset nd o.norm.wd sub (len.trans o.norm.lw.symm)
    rcases uses with ⟨a, ac, ay⟩ | high
    · exact False.elim (o.cw a ac (sub ay))
    rw [(perm.map _).sum_nat, List.map_congr_left (g := c) (fun _ hit => o.weighted hit)] at high
    omega
  | succ n ih =>
    have outside : ¬Y ⊆ W := by
      intro sub
      rcases uses with ⟨a, ac, ay⟩ | high
      · exact o.cw a ac (sub ay)
      have perm := perm_subset nd o.norm.wd sub (len.trans o.norm.lw.symm)
      rw [(perm.map _).sum_nat, List.map_congr_left (g := c) (fun _ hit => o.weighted hit)] at high
      omega
    by_cases ready : ∀ i ∈ Y, i ∈ W ∨ i ∈ C ∧ 0 < other c z i
    · obtain ⟨a, ay, aw⟩ : ∃ a ∈ Y, a ∉ W := by
        apply Classical.byContradiction
        intro none
        exact outside fun {k} hk => Decidable.byContradiction fun no => none ⟨k,hk,no⟩
      exact ⟨Y,nd,len,sum,⟨a,((ready a ay).resolve_left aw).1,ay⟩,ready⟩
    obtain ⟨a, ay, aw, bad⟩ : ∃ a ∈ Y, a ∉ W ∧ (a ∈ C → other c z a = 0) := by
      apply Classical.byContradiction
      intro none
      apply ready
      intro a ay
      by_cases aw : a ∈ W
      · exact .inl aw
      have pos : 0 < other c z a := Nat.pos_of_ne_zero (fun zero =>
        none ⟨a,ay,aw,fun _ => zero⟩)
      exact .inr ⟨Decidable.byContradiction
        (fun miss => none ⟨a,ay,aw,fun h => False.elim (miss h)⟩),pos⟩
    obtain ⟨h, hw, hy⟩ : ∃ h ∈ W, h ∉ Y := by
      apply Classical.byContradiction
      intro none
      have sub : W ⊆ Y := fun {_} hw => Decidable.byContradiction fun h => none ⟨_,hw,h⟩
      exact outside (perm_subset o.norm.wd nd sub (o.norm.lw.trans len.symm)).symm.subset
    have gain := swap_sum ay h (best c z C)
    rw [o.weighted hw] at gain
    have zero (ac : a ∈ C) : best c z C a = 0 := by simp [best,ac,bad ac]
    have le : best c z C a ≤ c h := by
      by_cases ac : a ∈ C
      · rw [zero ac]; exact Nat.zero_le _
      simp only [best, ite_eq_right ac]
      exact Nat.le_of_lt (o.larger hw aw ac)
    have clean := List.nodup_cons.mpr
      ⟨fun e => hy (List.mem_of_mem_erase e), nd.erase a⟩
    have size : (h :: Y.erase a).length = 3 := (List.perm_cons_erase ay).length_eq.symm.trans len
    apply ih clean size (by omega)
    · by_cases ac : a ∈ C
      · have := o.big_W hw
        have := o.norm.k_eq
        have := zero ac
        right
        omega
      rcases uses with ⟨b, bc, by'⟩ | high
      · exact .inl ⟨b,bc,List.mem_cons_of_mem _
          ((List.mem_erase_of_ne (show b ≠ a from fun e => ac (e ▸ bc))).mpr by')⟩
      · right; omega
    · have eq := ((List.perm_cons_erase ay).filter (fun k => decide (k ∉ W))).length_eq
      simp [rest, hw, aw] at eq enough ⊢
      omega

theorem reduce (fixed : Agree C x z)
    (nd : Y.Nodup) (len : Y.length = 3) (yes : v < (↑(Y.map (other c x)).sum : Int))
    (ac : a ∈ C) (ay : a ∈ Y) :
    ∃ V : List (Fin m), V.Nodup ∧ V.length = 3 ∧ v < (↑(V.map (best c z C)).sum : Int) ∧
      (∃ a ∈ C, a ∈ V) ∧ ∀ i ∈ V, i ∈ W ∨ i ∈ C ∧ 0 < other c z i := by
  have le (i) (_ : i ∈ Y) : other c x i ≤ best c z C i := by
    by_cases ic : i ∈ C
    · simp [best,ic,other,fixed i ic]
    · simp [best,ic,other]
  have := mass_sum_le le
  exact o.improve nd len (by omega) (.inl ⟨a,ac,ay⟩) _ (Nat.le_refl _)

#print axioms reduce

end Transfers.Triple.Origin
