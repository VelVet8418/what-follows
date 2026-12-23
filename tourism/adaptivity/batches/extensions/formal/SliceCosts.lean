import SliceTrim

/-!
# Clipping preserves decisions and all query budgets

The offset is computed from public capacities alone. Once the first
total is fixed, the second cap is translated by the change in the
largest k-capacity sum. The observed first entries are unchanged.
-/
namespace Transfers.Capacity

variable {m R b h k d : Nat} {c c' x : Row m} {E W : List (Fin m)}
  {u v v' : Int} {f g : Row m → Bool}

theorem same_second (lead : Leading c k b E) (hx : Feasible c R x)
    (shift : v' + (E.map c).sum = v + (E.map (clip R b c)).sum) :
    AboveN (other c x) k v ↔ AboveN (other (clip R b c) x) k v' := by
  have small := (feasible b).mpr hx
  have h := lead.clipped R
  have base := mass_other_sum (U := E) (fun i _ => hx.1 i)
  have base' := mass_other_sum (U := E) (fun i _ => small.1 i)
  have le := Batch.subtotal_le lead.nd x
  rw [hx.2] at le
  by_cases cheap : v + (R : Int) < (E.map c).sum
  · exact iff_of_true ⟨E,lead.nd,lead.len,by omega⟩ ⟨E,h.nd,h.len,by omega⟩
  have agree (W : List (Fin m)) (nd : W.Nodup) (len : W.length = k) :
      v < (↑(W.map (other c x)).sum : Int) ↔
      v' < (↑(W.map (other (clip R b c) x)).sum : Int) := by
    have bound := top_sum_le lead.nd lead.hi lead.lo nd (len.trans lead.len.symm)
    have bound' := top_sum_le h.nd h.hi h.lo nd (len.trans h.len.symm)
    have := same_deficit lead hx nd len
    have := mass_other_sum (U := W) (fun i _ => hx.1 i)
    have := mass_other_sum (U := W) (fun i _ => small.1 i)
    omega
  constructor
  · rintro ⟨W,nd,len,yes⟩
    exact ⟨W,nd,len,(agree W nd len).mp yes⟩
  rintro ⟨W,nd,len,yes⟩
  exact ⟨W,nd,len,(agree W nd len).mpr yes⟩

/-- Two problems with the same feasible first rows and the same labels. -/
structure Same (c c' : Row m) (R : Nat) (f g : Row m → Bool) : Prop where
  rows : ∀ x, Feasible c R x ↔ Feasible c' R x
  label : ∀ x, Feasible c R x → f x = g x

theorem Same.flip (s : Same c c' R f g) : Same c' c R g f :=
  ⟨fun x => (s.rows x).symm,fun x hx => (s.label x ((s.rows x).mpr hx)).symm⟩

theorem Same.tree (s : Same c c' R f g) (ha : AdaptiveAtMost c R f d) :
    AdaptiveAtMost c' R g d := by
  obtain ⟨t,solve,cost⟩ := ha
  refine ⟨t,fun x hx => ?_,fun x hx => cost x ((s.rows x).mpr hx)⟩
  have h := (s.rows x).mpr hx
  exact (solve x h).trans (s.label x h)

theorem Same.batch (s : Same c c' R f g) (hb : TwoBatchAtMost c R f d) :
    TwoBatchAtMost c' R g d := by
  obtain ⟨I,run⟩ := two_batch_iff.mp hb
  apply two_batch_iff.mpr
  refine ⟨I,?_⟩
  intro x hx
  obtain ⟨Q,len,cert⟩ := run x ((s.rows x).mpr hx)
  refine ⟨Q,len,?_⟩
  intro y z hy hz ay az same
  have ly := (s.rows y).mpr hy
  have lz := (s.rows z).mpr hz
  rw [← s.label y ly,← s.label z lz]
  exact cert y z ly lz ay az same

theorem Same.list (s : Same c c' R f g) (ok : Sufficient c R f W) : Sufficient c' R g W := by
  intro y z hy hz agree
  have ly := (s.rows y).mpr hy
  have lz := (s.rows z).mpr hz
  rw [← s.label y ly,← s.label z lz]
  exact ok y z ly lz agree

theorem Same.optima (s : Same c c' R f g) (D B F P : Nat) (order : List (Fin m)) :
    (AdaptiveMinimum c R f D ↔ AdaptiveMinimum c' R g D) ∧
    (TwoBatchMinimum c R f B ↔ TwoBatchMinimum c' R g B) ∧
    (Minimum c R f F ↔ Minimum c' R g F) ∧
    (PrefixMinimum c R f order P ↔ PrefixMinimum c' R g order P) := by
  have tree (d) : AdaptiveAtMost c R f d ↔ AdaptiveAtMost c' R g d := ⟨s.tree,s.flip.tree⟩
  have batch (d) : TwoBatchAtMost c R f d ↔ TwoBatchAtMost c' R g d := ⟨s.batch,s.flip.batch⟩
  have lists (Q) : Sufficient c R f Q ↔ Sufficient c' R g Q := ⟨s.list,s.flip.list⟩
  simp only [AdaptiveMinimum,TwoBatchMinimum,Minimum,PrefixMinimum,tree,batch,lists,and_self,iff_self]

def translate (c : Row m) (E : List (Fin m)) (R b : Nat) (v : Int) : Int :=
  v + (E.map (clip R b c)).sum - (E.map c).sum

/-- Use any leading k-set, with b the capacity at its boundary.
The first rank and both original integer caps are arbitrary. -/
theorem reduction (lead : Leading c k b E) (pos : ∀ i, 0 < c i) (positive : 0 < R)
    (h : Nat) (u v : Int) :
    (∀ i, 0 < clip R b c i ∧ clip R b c i ≤ 3*R) ∧
    (∀ i j, c i ≤ c j → clip R b c i ≤ clip R b c j) ∧
    Same c (clip R b c) R (voteN c h k u v)
      (voteN (clip R b c) h k u (translate c E R b v)) := by
  refine ⟨?_,fun _ _ le => ordered le,fun _ => (feasible b).symm,?_⟩
  · intro i
    have := bounds R b (c i)
    have := pos i
    unfold clip
    omega
  intro x hx
  rw [Bool.eq_iff_iff,voteN_true,voteN_true,PassN,PassN]
  exact and_congr_right fun _ => same_second lead hx (by unfold translate; omega)

#print axioms same_second
#print axioms Same.optima
#print axioms reduction

end Transfers.Capacity
