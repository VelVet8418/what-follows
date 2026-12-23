import SevenWideTail
namespace Transfers.SevenTight
open SevenSmall ThirdPosition
variable {R : Nat} {c x : Row 7} {V : Int} {i j k : Col}

theorem Wide.third (g : Wide c R V) (e : Edge c V i j) (hx : Feasible c R x)
    (yes : label c R V x = true) (hk : k ∈ core) (ik : i ≠ k) (jk : j ≠ k)
    (tot : x i+x j+x k=R) (big : (mass c core : Int) < V+c i+c j+x k) (small : x k ≤ c 5) :
    c k = c 5+1 ∧ (mass c core : Int) = V+c i+c j+1 := by
  obtain ⟨_,W,nw,lw,high⟩ := voteN_true.mp yes
  let E := [i,j,k]
  let Z := W.filter fun a => decide (a ∉ E)
  have ne : E.Nodup := by simp [E,e.ne,ik,jk]
  have mem (r) : r ∈ Z ↔ r ∈ W ∧ r ∉ E := by simp [Z]
  have nz : Z.Nodup := nw.filter _
  have nd := Gates.paired ne nz (fun r hr hz => ((mem r).mp hz).2 hr)
  have sub : Z ⊆ W := fun _ hz => ((mem _).mp hz).1
  have left : E ⊆ E ++ Z := fun _ h => List.mem_append.mpr (.inl h)
  have right : W ⊆ E ++ Z := by
    intro r hr
    by_cases he : r ∈ E
    · exact left he
    exact List.mem_append.mpr (.inr ((mem _).mpr ⟨hr,he⟩))
  have totalx := Gap.mass_sub ne left x
  change (E.map x).sum ≤ _ at totalx
  have eqE : (E.map x).sum = R := by simp [E]; omega
  rw [eqE] at totalx
  have y := Gap.mass_sub nw right (other c x)
  have eq := mass_other_sum (U := E ++ Z) (c := c) (x := x) (fun r _ => hx.1 r)
  have cap := g.cap
  have drop := g.drop hk
  have upper := e.hi
  have lower := e.lo
  by_cases large : 3 ≤ Z.length
  · have back := Gap.reverse_sub nz sub (by omega)
    have all : (5 :: core).Nodup := by decide
    have hi (r) (hr : r ∈ (5 : Col) :: core) : c 5 ≤ c r := g.desc _ _
      ((by decide : ∀ r : Col, r ∈ 5 :: core → r ≤ 5) r hr)
    have lo (r) (hr : r ∉ (5 : Col) :: core) : c r ≤ c 5 := g.toOrdered.tail_le
      (fun h => hr (List.mem_cons.mpr (.inr h)))
    have ub := OrderedGap.top_bound all hi lo nd (by
      have := nz.length_le_of_subset sub
      rw [List.length_append,show E.length = 3 from rfl,show ((5 : Col)::core).length=6 from rfl]
      omega)
    have other' := Six.sum_mono (other c x) c W (fun _ _ => Nat.sub_le _ _)
    have extra := Gap.mass_sub nw back c
    rw [List.map_append,List.sum_append,show (E.map c).sum=c i+(c j+(c k+0)) from rfl,
      List.map_cons,List.sum_cons] at ub
    unfold mass at *
    omega
  have size : Z.length=2 := by
    have lead := four_leading g.toOrdered
    have low := g.lower
    unfold mass at low
    by_cases short : Z.length ≤ 1
    · have ub := OrderedGap.top_bound lead.nd lead.hi lead.lo nd (by
        rw [List.length_append,show E.length=3 from rfl,lead.len]; omega)
      omega
    omega
  have lead := core_leading g.toOrdered
  have ub := OrderedGap.top_bound lead.nd lead.hi lead.lo nd (by
    rw [List.length_append,show E.length=3 from rfl,size,lead.len]; decide)
  have unique (a b : Col) (ae : a ∈ E) (be : b ∈ E) (ab : a ≠ b)
      (aw : a ∈ W) (bw : b ∈ W) : False := by
    have na : a ∉ Z := fun h => ((mem _).mp h).2 ae
    have nb : b ∉ Z := fun h => ((mem _).mp h).2 be
    have clean : (a :: b :: Z).Nodup := by simp [na,nb,ab,nz]
    have bad := clean.length_le_of_subset
      (List.cons_subset.mpr ⟨aw,List.cons_subset.mpr ⟨bw,sub⟩⟩)
    rw [List.length_cons,List.length_cons,size,lw] at bad
    omega
  have wk : k ∈ W := by
    apply Decidable.byContradiction
    intro miss
    have ext := Gap.mass_sub (List.nodup_cons.mpr ⟨miss,nw⟩)
      (List.cons_subset.mpr ⟨left (by simp [E] : k ∈ E),right⟩) (other c x)
    rw [List.map_cons,List.sum_cons] at ext
    have ok : other c x k = c k-x k := rfl
    unfold mass at drop
    omega
  have wi : i ∉ W := fun h => unique i k (by simp [E]) (by simp [E]) ik h wk
  have wj : j ∉ W := fun h => unique j k (by simp [E]) (by simp [E]) jk h wk
  have clean : (i :: j :: W).Nodup := by simp [wi,wj,e.ne,nw]
  have ext := Gap.mass_sub clean (List.cons_subset.mpr ⟨left (by simp [E] : i ∈ E),
    List.cons_subset.mpr ⟨left (by simp [E] : j ∈ E),right⟩⟩) (other c x)
  simp only [List.map_cons,List.sum_cons] at ext
  have oi : other c x i = c i-x i := rfl
  have oj : other c x j = c j-x j := rfl
  unfold mass at upper big
  omega

#print axioms Wide.third
end Transfers.SevenTight
