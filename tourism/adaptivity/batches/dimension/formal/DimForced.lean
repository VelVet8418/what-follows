import DimRestriction

/-!
# Positions required in every passing second witness

The complement of any set larger than J is too short to suffice.
Consequently the set contains a changing transfer. A set of positions
required in every witness cannot have such a transfer internally.
-/

namespace Transfers.Dimension

variable {m : Nat} {c z x y : Row m} {R h k d : Nat} {u v : Int}
  {O Y J Q : List (Fin m)} {i j a b : Fin m}

variable {w t e : Fin m} {V : List (Fin m)}


variable {s : Nat} {T : List (Fin m)}

structure Dominant (c : Row m) (Y : List (Fin m)) (s : Nat) : Prop where
  high : ∀ a ∈ Y, s ≤ c a
  low : ∀ a, a ∉ Y → c a ≤ s

namespace Support

variable (p : Support c z R h k d u v O Y J i j)
include p


theorem inside_edge (nd : V.Nodup) (long : J.length < V.length) :
    ∃ a ∈ V, ∃ b ∈ V, Edge c R (voteN c h k u v) a b := by
  apply Classical.byContradiction
  intro no
  let Q := free (List.finRange m) V
  have yes : Sufficient c R (voteN c h k u v) Q := by
    apply sufficient_iff_covers.mpr
    intro a b edge
    by_cases av : a ∈ V
    · by_cases bv : b ∈ V
      · exact False.elim (no ⟨a,av,b,bv,edge⟩)
      exact .inr (mem_free.mpr ⟨List.mem_finRange _,bv⟩)
    exact .inl (mem_free.mpr ⟨List.mem_finRange _,av⟩)
  have len : (V ++ Q).length = (List.finRange m).length :=
    (partition_by nd (List.nodup_finRange m) (fun {_} _ => List.mem_finRange _)).length_eq
  rw [List.length_append,List.length_finRange] at len
  have := p.lim.fixed.1 _ yes
  have := p.js
  have := p.size
  omega

private theorem mandatory (dom : Dominant c Y s)
    (ay : a ∈ Y) (large : s + 2 ≤ c a) (nd : T.Nodup) (len : T.length = k)
    (pass : v < (↑(T.map (other c x)).sum : Int)) : a ∈ T := by
  apply Decidable.byContradiction
  intro miss
  let g := answerAt c a (c a - 2)
  have off (b) (ba : b ≠ a) : g b = c b := by simp [g,answerAt,ba]
  have le : (T.map (other c x)).sum ≤ (T.map g).sum := by
    apply mass_sum_le
    intro b hb
    rw [off b (fun e => miss (e ▸ hb)),other]
    omega
  have top : (T.map g).sum ≤ (Y.map g).sum := by
    apply top_sum_le (s := s) p.ynd _ _ nd (len.trans p.ys.symm)
    · intro b by'
      by_cases ba : b = a
      · have : g a = c a - 2 := by simp [g,answerAt]
        rw [ba]
        omega
      rw [off b ba]
      exact dom.high b by'
    intro b by'
    rw [off b (fun e => by' (e ▸ ay))]
    exact dom.low b by'
  have eq : (Y.map g).sum + c a = (Y.map c).sum + (c a - 2) :=
    changed_sum p.ynd ay c _
  have := p.tight
  omega

private theorem preserve (dom : Dominant c Y s)
    (ay : a ∈ Y) (by' : b ∈ Y) (ga : s + 2 ≤ c a) (gb : s + 2 ≤ c b)
    (hx : Feasible c R x) (hy : Feasible c R y) (tr : Transfer a b x y)
    (yes : voteN c h k u v x = true) : voteN c h k u v y = true := by
  obtain ⟨first,T,nd,len,big⟩ := voteN_true.mp yes
  have atA := p.mandatory dom ay ga nd len big
  have atB := p.mandatory dom by' gb nd len big
  have top := top_sum_le p.ynd dom.high dom.low nd (len.trans p.ys.symm)
  have cap := mass_other_sum (x := x) (c := c) (U := T) (fun t _ => hx.1 t)
  have xa := cut_sum atA x
  have xb := cut_sum ((List.mem_erase_of_ne tr.distinct.symm).mpr atB) x
  have := p.tight
  have := tr.loss
  have := tr.gain
  have r : Rearranged [a,b] x y := by
    constructor
    · have e : y a = x b := by omega
      have f : y b = x a := by omega
      simp only [List.map_cons,List.map_nil,e,f]
      exact List.Perm.swap _ _ _
    intro t ht
    rw [List.mem_cons,List.mem_singleton,not_or] at ht
    exact (tr.off t ht.1 ht.2).symm
  have sum := transfer_sum (Batch.comp_transfer tr hx hy) nd
  rw [ite_eq_left atA,ite_eq_left atB] at sum
  exact voteN_true.mpr ⟨r.peak (by simp [tr.distinct]) first,T,nd,len,by omega⟩

theorem forced_limit (dom : Dominant c Y s) (nv : V.Nodup) (sub : V ⊆ Y)
    (high : ∀ a ∈ V, s + 2 ≤ c a) : V.length ≤ J.length := by
  apply Nat.le_of_not_gt
  intro long
  obtain ⟨a,av,b,bv,x,y,hx,hy,tr,ne⟩ := p.inside_edge nv long
  apply ne
  rw [Bool.eq_iff_iff]
  exact ⟨p.preserve dom (sub av) (sub bv) (high a av) (high b bv) hx hy tr,
    p.preserve dom (sub bv) (sub av) (high b bv) (high a av) hy hx
      ⟨tr.distinct.symm,tr.gain,tr.loss,fun t tb ta => (tr.off t ta tb).symm⟩⟩

theorem has_equal (mn : Lowest c Y w) : ∃ b ∈ O, c b = c w ∧ J.length = 1 := by
  apply Classical.byContradiction
  intro no
  have dom : Dominant c Y (c w - 2) := by
    constructor
    · intro a ay
      have := mn.low a ay
      omega
    intro a ay
    rcases p.members a with ao | h | aj
    · have := (p.restricted mn ao).resolve_right fun e => no ⟨a,ao,e⟩
      omega
    · exact False.elim (ay h)
    rw [p.ones a aj]
    have := p.atLeast mn.mem
    omega
  have le := p.forced_limit dom p.ynd (List.Subset.refl Y)
    (fun a ha => by have := mn.low a ha; have := p.atLeast mn.mem; omega)
  have := p.js
  have := p.ys
  have := p.ranks
  have := p.lim.depth
  omega

end Support

#print axioms Support.has_equal

end Transfers.Dimension
