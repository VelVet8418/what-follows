import SevenFrame

/-!
# A witness allowed to overlap the leading position

If a pass fills i and the other three capacities in the top four can
witness the second test even after all remaining first mass is removed,
then the adversary can choose the mobile position anywhere else.
-/
namespace Transfers.SevenTight
open ThirdPosition

variable {R d D B : Nat} {c : Row 7} {V : Int} {i : Fin 7}

theorem Hard.overlap (g : Hard c R V d)
    (hi : i ∈ four) (ne : i ≠ 0)
    (extra : 4 ≤ R-c i) (fits : R ≤ c 0 + c i + 2)
    (wide : (R : Int) + V ≤ mass c four) : False := by
  let W := four.erase i
  have nf : four.Nodup := by decide
  have nw : W.Nodup := nf.erase i
  have wi : i ∉ W := nf.not_mem_erase
  have len : W.length = 3 := by
    rw [show W = four.erase i from rfl,List.length_erase_of_mem hi]; rfl
  have whole : mass c four = c i + (W.map c).sum := Batch.list_mass c hi
  have size := g.depth
  have room := g.room
  have bound : i ≤ 4 := (by decide : ∀ i : Fin 7, i ∈ four → i ≤ 4) i hi
  have big := Nat.le_trans room.1 (g.desc i 4 bound)
  let b := R-c i-2
  have bb : 2 ≤ b ∧ b ≤ c 0 := by unfold b; omega
  have sum : c i+b+2 = R := by unfold b; omega
  have step (E : List (Fin 7)) (nd : (i :: 0 :: E).Nodup)
      (length : E.length = d) (space : ∀ p ∈ E, 2 ≤ c p) : False := by
    have good : Test c R 3 (V-1) i 0 (c i) b 2 E := by
      refine ⟨g.pos,nd,big,bb.1,by decide,?_⟩
      intro p hp
      let x := triple i 0 (c i) b 2 p
      obtain ⟨hx,yes⟩ := viable nd hp (Nat.le_refl (c i)) bb.2 (space p hp) sum
        (W := []) (v := -3) (by decide) rfl (by simp) (by simp) (by simp)
      have first := (voteN_true.mp yes).1
      have bound := Batch.subtotal_le (List.nodup_cons.mpr ⟨wi,nw⟩) x
      have totalx : total x = R := hx.2
      rw [totalx,List.map_cons,List.sum_cons,show x i = c i by simp [x,triple]] at bound
      have balance := mass_other_sum (U := W) (x := x) (c := c) (fun l _ => hx.1 l)
      refine ⟨hx,voteN_true.mpr ⟨first,W,nw,len,?_⟩⟩
      change V-1 < (↑(W.map (other c x)).sum : Int)
      omega
    have out := good.lower (by omega) (by omega) g.tree
    simp only [List.length_cons] at out
    omega
  let L := (core.erase i).erase 0
  have ni : i ∈ core := (by decide : ∀ i : Fin 7, i ∈ four → i ∈ core) i hi
  have nc : core.Nodup := by decide
  have z : (0 : Fin 7) ∈ core.erase i := nc.mem_erase_iff.mpr ⟨ne.symm,by decide⟩
  have nl : L.Nodup := (nc.erase i).erase 0
  have il : i ∉ L := fun h => nc.not_mem_erase (((nc.erase i).mem_erase_iff.mp h).2)
  have zl : (0 : Fin 7) ∉ L := (nc.erase i).not_mem_erase
  have length : L.length = 3 := by
    unfold L
    rw [List.length_erase_of_mem z,List.length_erase_of_mem ni]; rfl
  have subset : L ⊆ core :=
    fun _ h => (nc.mem_erase_iff.mp (((nc.erase i).mem_erase_iff.mp h).2)).2
  have enough (k) (hk : k ∈ L) : 2 ≤ c k := Nat.le_trans room.1
    (g.desc k 4 ((by decide : ∀ k : Fin 7, k ∈ core → k ≤ 4) k (subset hk)))
  rcases size with eq|eq
  · exact step L (by simp [ne,il,zl,nl]) (length.trans eq.symm) enough
  have miss : (5 : Fin 7) ∉ core := by decide
  have fl : (5 : Fin 7) ∉ L := fun h => miss (subset h)
  have fi : i ≠ 5 := fun e => miss (e ▸ ni)
  refine step (5 :: L) (by simp [ne,il,zl,nl,fl,fi]) (by rw [List.length_cons,length,eq]) ?_
  intro k hk
  rcases List.mem_cons.mp hk with rfl|h
  · exact room.2 eq
  exact enough k h

theorem Hard.tail (g : Hard c R V d) (loss : V + 2 ≤ (mass c top : Int)) :
    c 3 + c 4 + (if d = 3 then c 4 else c 5) < R := by
  rcases g.pair (i := 3) (j := 4) (by decide) (by decide) (by decide) with h|h
  · simp only [mass,core,top,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at h loss
    omega
  exact h

theorem Hard.narrow (g : Hard c R V d) (loss : V + 2 ≤ (mass c top : Int)) :
    (mass c four : Int) < R + V := by
  apply Int.lt_of_not_ge
  intro wide
  have end' := g.tail loss
  have cap := g.cap
  have first := g.first
  have room := g.room
  have len := g.depth
  have enough : 2 ≤ (if d = 3 then c 4 else c 5) := by split <;> omega
  by_cases long : 4 ≤ R-c 1
  · exact g.overlap (i := 1) (by decide) (by decide) long (by omega) wide
  have := g.desc 0 1 (by decide)
  have := g.desc 3 4 (by decide)
  exact g.overlap (i := 3) (by decide) (by decide) (by omega) (by omega) wide

theorem overlap_bound (o : Ordered c) (high : 6 ≤ R)
    (wide : (R : Int) + V ≤ mass c four) (loss : V + 2 ≤ (mass c top : Int))
    (tree : AdaptiveAtMost c R (label c R V) D) :
    TwoBatchAtMost c R (label c R V) (D+1) := by
  have cap : (R : Int) + V ≤ mass c core := by
    simp only [mass,core,four,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at wide ⊢
    omega
  exact Classical.byContradiction fun h =>
    (Int.not_le.mpr (Hard.narrow ⟨o,high,cap,tree,h⟩ loss)) wide

theorem overlap_gap (o : Ordered c) (high : 6 ≤ R)
    (wide : (R : Int) + V ≤ mass c four) (loss : V + 2 ≤ (mass c top : Int))
    (tree : AdaptiveMinimum c R (label c R V) D)
    (batch : TwoBatchMinimum c R (label c R V) B) : B ≤ D+1 :=
  batch.2 _ (overlap_bound o high wide loss tree.1)

#print axioms Hard.overlap
#print axioms overlap_gap

end Transfers.SevenTight
