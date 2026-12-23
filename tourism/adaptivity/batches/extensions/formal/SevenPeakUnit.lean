import SevenHide
import SevenSquare

/-!
# A tight complementary triple excludes mobile units at depth three
-/
namespace Transfers.SevenTight
open ThirdPosition

variable {R d : Nat} {c x : Row 7} {V : Int} {t : Tree 7}
variable {i j k : Fin 7} {W : List (Fin 7)}

theorem core_leading (o : Ordered c) : Capacity.Leading c 5 (c 4) core := by
  refine ⟨by decide,rfl,?_,?_⟩
  · intro k hk
    exact o.desc k 4 ((by decide : ∀ k : Fin 7, k ∈ core → k ≤ 4) k hk)
  intro k hk
  exact o.desc 4 k ((by decide : ∀ k : Fin 7, k ∉ core → 4 ≤ k) k hk)

theorem at_most_mass (x : Row 7) (h : i ∈ W) : x i ≤ mass x W := by
  unfold mass
  rw [Batch.list_mass x h]
  omega

theorem Hard.need (g : Hard c R V d) (near : (mass c top : Int) ≤ V+1)
    (nd : W.Nodup) (len : W.length = 3) (ok : V ≤ (mass c W : Int))
    (hi : i ∈ [(0 : Fin 7),1]) : i ∈ W := by
  have := g.mandatory_two near
  have := g.desc i 1 ((by decide : ∀ i : Fin 7, i ∈ [0,1] → i ≤ 1) i hi)
  exact g.toOrdered.required nd len ok (by omega)

theorem Shallow.alternative (g : Shallow c R V t)
    (hx : Feasible c R x) (yes : label c R V x = true)
    (tail : x j = 1)
    (forbid : ∀ u ∈ [(0 : Fin 7),1], j ≠ u ∧ x u < c u ∧
      ∀ y, Feasible c R y → Transfer j u x y → label c R V y ≠ true) :
    j ∈ t.path x ∨ [0,1] ⊆ t.path x := by
  by_cases hit : j ∈ t.path x
  · exact .inl hit
  right
  intro u hu
  obtain ⟨ne,room,bad⟩ := forbid u hu
  obtain ⟨y,hy,tr⟩ := Batch.move_unit hx ne (by omega) room
  apply Decidable.byContradiction
  intro away
  have eq := unchanged (Batch.transfer_agree tr hit away)
  rw [g.solves _ hx,g.solves _ hy,yes] at eq
  exact bad y hy tr eq.symm

theorem Hard.no_tight_pair (g : Hard c R V d) (near : (mass c top : Int) ≤ V+1)
    (which : k ∈ [(3 : Fin 7),4])
    (eq : (mass c core : Int) = V + c 2 + c k) : False := by
  have depth := g.peak_three near
  subst d
  obtain ⟨t,sol,dep⟩ := g.tree
  have sh : Shallow c R V t := ⟨g.pos,sol,dep⟩
  have total := g.cap
  have high := g.high
  have big := g.room.1
  have := g.desc 2 4 (by decide)
  have := g.desc k 4 ((by decide : ∀ k : Fin 7, k ∈ [3,4] → k ≤ 4) k which)
  let a := min (c 2) (R-3)
  let b := R-1-a
  have aa : 2 ≤ a ∧ a ≤ c 2 := by unfold a; omega
  have bb : 2 ≤ b ∧ b ≤ c k := by unfold b a; omega
  have sum : a+b+1 = R := by unfold b a; omega
  let P := triple 2 k a b 1
  let base : Row 7 := fun l => if l = 2 then a else if l = k then b else 0
  have same (j) (_ : j ∈ [(5 : Fin 7),6]) (l) (ne : l ≠ j) : P j l = base l := by
    simp [P,base,triple,ne]
  obtain ⟨j,hj,last⟩ := choose_last P base same t ⟨5,by decide⟩
  have ne : (2 : Fin 7) ≠ k := (by decide : ∀ k : Fin 7, k ∈ [3,4] → 2 ≠ k) k which
  have nd : [(2 : Fin 7),k,j].Nodup :=
    (by decide : ∀ k j : Fin 7, k ∈ [3,4] → j ∈ [5,6] → [2,k,j].Nodup) k j which hj
  let W := (core.erase 2).erase k
  have nc : core.Nodup := by decide
  have two : (2 : Fin 7) ∈ core := by decide
  have place : k ∈ core.erase 2 :=
    (by decide : ∀ k : Fin 7, k ∈ [3,4] → k ∈ core.erase 2) k which
  have all : mass c core = c 2 + (c k + mass c W) := by
    unfold mass W
    rw [Batch.list_mass c two,Batch.list_mass c place]
  have p : Pass c R V (P j) [2,k,j] :=
    triple_pass nd (by omega) (by omega) ⟨by decide,g.pos _⟩ sum
      ((nc.erase 2).erase k) (by rw [List.length_erase_of_mem place,List.length_erase_of_mem two]; rfl)
      ((by decide : ∀ k j : Fin 7, k ∈ [3,4] → j ∈ [5,6] →
        ∀ l ∈ (core.erase 2).erase k, l ∉ [2,k,j]) k j which hj)
      (by change V ≤ (mass c W : Int); omega)
  have bi : 2 ≤ P j 2 := by simpa [P,triple] using aa.1
  have bk : 2 ≤ P j k := by simpa [P,triple,Ne.symm ne] using bb.1
  have unit : P j j = 1 := by
    have := List.nodup_cons.mp nd
    simp at this
    simp [P,triple,Ne.symm this.1.2,Ne.symm this.2]
  have fixed : [(2 : Fin 7),k] ⊆ t.path (P j) := by
    apply List.cons_subset.mpr
    exact ⟨sh.forced p (by simp) bi,by simpa using sh.forced p (by simp) bk⟩
  have alt : j ∈ t.path (P j) ∨ [0,1] ⊆ t.path (P j) := by
    apply sh.alternative p.feasible p.yes unit
    intro u hu
    have off : u ∉ [(2 : Fin 7),k,j] :=
      by simp at hu hj which ⊢; omega
    simp at off
    refine ⟨Ne.symm off.2.2,?_,?_⟩
    · rw [p.off u (by simp [off])]
      exact g.pos _
    intro y hy tr yes
    obtain ⟨_,L,nl,ll,bound⟩ := voteN_true.mp yes
    obtain ⟨ok,allow⟩ := g.toOrdered.allowance near hy nl ll bound
    have ui := g.need near nl ll ok hu
    have gain := tr.gain
    have atU := at_most_mass y ui
    have iL : (2 : Fin 7) ∉ L := by
      intro h
      have := tr.off 2 (by simp at nd; exact nd.1.2) (Ne.symm off.1)
      have := at_most_mass y h
      omega
    have kL : k ∉ L := by
      intro h
      have := tr.off k (by simp at nd; exact nd.2) (Ne.symm off.2.1)
      have := at_most_mass y h
      omega
    have leading := core_leading g.toOrdered
    have le := OrderedGap.top_bound leading.nd leading.hi leading.lo
      (show (2 :: k :: L).Nodup by simp [nl,ne,iL,kL])
      (by rw [List.length_cons,List.length_cons,ll,leading.len]; decide)
    simp only [List.map_cons,List.sum_cons] at le
    have := mass_other_sum (U := L) (x := y) (c := c) (fun l _ => hy.1 l)
    unfold mass at atU eq
    omega
  have len := dep _ p.feasible
  rcases alt with hit|cover
  · have unique := (by decide : ∀ k : Fin 7, k ∈ [3,4] →
      ([(2 : Fin 7),k] ++ [5,6]).Nodup) k which
    have bad := unique.length_le_of_subset (List.append_subset.mpr ⟨fixed,last.cover hit⟩)
    change 4 ≤ _ at bad
    omega
  have unique := (by decide : ∀ k : Fin 7, k ∈ [3,4] →
    ([(2 : Fin 7),k] ++ [0,1]).Nodup) k which
  have bad := unique.length_le_of_subset (List.append_subset.mpr ⟨fixed,cover⟩)
  change 4 ≤ _ at bad
  omega

#print axioms Hard.no_tight_pair

end Transfers.SevenTight
