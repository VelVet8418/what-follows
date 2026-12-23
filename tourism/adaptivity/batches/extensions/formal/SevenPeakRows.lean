import SevenFork

/-!
# Two families of real passing rows near the maximum second peak
-/
namespace Transfers.SevenTight
open ThirdPosition

variable {R d : Nat} {c x : Row 7} {V : Int} {i j k : Fin 7}
variable {a b w : Nat} {W : List (Fin 7)}

theorem triple_pass (nd : [i,j,k].Nodup)
    (aa : 0 < a ∧ a ≤ c i) (bb : 0 < b ∧ b ≤ c j) (ww : 0 < w ∧ w ≤ c k)
    (sum : a+b+w = R) (nw : W.Nodup) (len : W.length = 3)
    (away : ∀ l ∈ W, l ∉ [i,j,k]) (suff : V ≤ (mass c W : Int)) :
    Pass c R V (triple i j a b w k) [i,j,k] := by
  let X := triple i j a b w k
  obtain ⟨hx,yes⟩ := viable nd (by simp : k ∈ [k]) aa.2 bb.2 ww.2 sum
    (W := []) (v := -(↑w : Int)-1) (by decide) rfl (by simp) (by simp) (by simp; omega)
  have off (l) (hl : l ∉ [i,j,k]) : X l = 0 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hl
    simp [X,triple,hl.1,hl.2.1,hl.2.2]
  have eq : W.map (other c X) = W.map c := List.map_congr_left
    fun l hl => by simp [other,off l (away l hl)]
  have on (l) (hl : l ∈ [i,j,k]) : 0 < X l := by
    have ia := (List.nodup_cons.mp nd).1
    have ja := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
    simp at ia ja
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl
    · simpa [X,triple] using aa.1
    · simpa [X,triple,Ne.symm ia.1] using bb.1
    · simpa [X,triple,Ne.symm ia.2,Ne.symm ja] using ww.1
  refine ⟨hx,voteN_true.mpr ⟨(voteN_true.mp yes).1,W,nw,len,?_⟩,nd,rfl,on,off⟩
  change V-1 < (↑(W.map (other c X)).sum : Int)
  rw [eq]
  unfold mass at suff
  omega

def candidates (E : List (Fin 7)) (c : Row 7) (R : Nat) (V : Int) (k : Fin 7) (w : Nat) :=
  ∃ (X : Fin 7 → Row 7) (base : Row 7),
    (∀ i ∈ E, ∀ l, l ≠ i → X i l = base l) ∧
    ∀ i ∈ E, Pass c R V (X i) [i,4,k] ∧ 2 ≤ X i i ∧ 2 ≤ X i 4 ∧ X i k = w

theorem Hard.probes (g : Hard c R V d)
    (near : (mass c top : Int) ≤ V+1)
    (E : List (Fin 7)) (sub : E ⊆ four)
    (enough : ∀ i ∈ E, V ≤ (mass c four : Int) - c i)
    (tail : k = 5 ∨ k = 6) (ww : 1 ≤ w ∧ w ≤ 2 ∧ w ≤ c k) :
    candidates E c R V k w := by
  have size : R ≤ c 3+c 4+1 := by
    have cap := g.cap
    simp only [mass,core,top,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap near
    omega
  have big := g.room.1
  have lead := g.desc 3 4 (by decide)
  have high := g.high
  let a := min (c 3) (R-w-2)
  let b := R-w-a
  have aa : 2 ≤ a ∧ a ≤ c 3 := by unfold a; omega
  have bb : 2 ≤ b ∧ b ≤ c 4 := by unfold b a; omega
  have sum : a+b+w = R := by unfold b a; omega
  refine ⟨fun i => triple i 4 a b w k,
    fun l => if l = 4 then b else if l = k then w else 0,
    fun i _ l h => by simp [triple,h],?_⟩
  intro i hi
  have u := sub hi
  have i4 : i ≠ 4 := (by decide : ∀ i : Fin 7, i ∈ four → i ≠ 4) i u
  have k4 : k ≠ 4 := (by decide : ∀ k : Fin 7, k = 5 ∨ k = 6 → k ≠ 4) k tail
  have ik : i ≠ k :=
    (by decide : ∀ i k : Fin 7, i ∈ four → k = 5 ∨ k = 6 → i ≠ k) i k u tail
  have nd : four.Nodup := by decide
  have eq : mass c four = c i + (four.erase i |>.map c).sum := Batch.list_mass c u
  have val := enough i hi
  have lead' := g.desc i 3 ((by decide : ∀ i : Fin 7, i ∈ four → i ≤ 3) i u)
  refine ⟨triple_pass (W := four.erase i) (by simp [i4,ik,Ne.symm k4])
    (by omega) (by omega) (by omega) sum (nd.erase i)
    (by rw [List.length_erase_of_mem u]; rfl) ?_ ?_,?_,?_,?_⟩
  · exact (by decide : ∀ i k : Fin 7, k = 5 ∨ k = 6 →
      ∀ l ∈ four.erase i, l ∉ [i,4,k]) i k tail
  · unfold mass
    omega
  · simpa [triple] using aa.1
  · simpa [triple,Ne.symm i4] using bb.1
  · simp [triple,Ne.symm ik,k4]

theorem Hard.mandatory_two (g : Hard c R V d) (near : (mass c top : Int) ≤ V+1) :
    (mass c four : Int) - c 1 < V := by
  apply Int.lt_of_not_ge
  intro le
  have sub : mobile ⊆ four := by decide
  have enough (i) (hi : i ∈ mobile) : V ≤ (mass c four : Int) - c i := by
    have := g.desc 1 i ((by decide : ∀ i : Fin 7, i ∈ mobile → 1 ≤ i) i hi)
    omega
  rcases g.depth with h|h
  · subst d
    obtain ⟨X,b,same,rows⟩ := g.probes near mobile sub enough (k := 5) (.inl rfl)
      (w := 1) ⟨by decide,by decide,g.pos _⟩
    obtain ⟨t,sol,dep⟩ := g.tree
    exact no_mobile_three ⟨g.pos,sol,dep⟩ X b same fun i hi =>
      ⟨(rows i hi).1,(rows i hi).2.1,(rows i hi).2.2.1⟩
  subst d
  obtain ⟨P,b,sp,px⟩ := g.probes near mobile sub enough (k := 5) (.inl rfl)
    (w := 2) ⟨by decide,by decide,g.room.2 rfl⟩
  obtain ⟨Q,e,sq,qy⟩ := g.probes near mobile sub enough (k := 6) (.inr rfl)
    (w := 1) ⟨by decide,by decide,g.pos _⟩
  obtain ⟨t,sol,dep⟩ := g.tree
  apply no_mobile_four g.pos sol dep P Q b e sp sq
  · exact fun i hi => ⟨(px i hi).1,(px i hi).2.1,(px i hi).2.2.1,
      Nat.le_of_eq (px i hi).2.2.2.symm⟩
  exact fun i hi => ⟨(qy i hi).1,(qy i hi).2.1,(qy i hi).2.2.1⟩

#print axioms Hard.mandatory_two

end Transfers.SevenTight
