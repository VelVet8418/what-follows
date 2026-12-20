import DimSolo

/-!
# Paying for an increase at the distinguished position
-/

namespace Transfers.Dimension

open Transfers.One

variable {m : Nat} {c z x y : Row m} {R h k d s t : Nat} {u v : Int}
  {W X V B N Q : List (Fin m)} {a b i j : Fin m}

theorem support_gain (sup : Supports (other c x) k v W) (hx : Feasible c R x)
    (hy : Feasible c R y) (tr : Transfer a b x y) (aw : a ∈ W) :
    AboveN (other c y) k v := by
  obtain ⟨V,nd,len,sub,above⟩ := sup
  have eq := transfer_sum (Batch.comp_transfer tr hx hy) nd
  rw [ite_eq_left (sub aw)] at eq
  have le : (if b ∈ V then 1 else 0) ≤ 1 := by split <;> omega
  exact ⟨V,nd,len,by omega⟩

theorem raised_cut (cut : Cut x h s u X) (tr : Transfer a b x y)
    (ax : a ∉ X) (bx : b ∈ X) : Cut y h s (u+1) X := by
  have eq := transfer_sum tr cut.nd
  rw [ite_eq_left bx,ite_eq_right ax] at eq
  have sum := cut.cap
  refine ⟨cut.nd,cut.len,by omega,?_,?_⟩
  · intro w hw
    have := cut.high w hw
    by_cases wb : w = b
    · subst w
      rw [tr.gain]
      omega
    rw [← tr.off w (fun e => ax (e ▸ hw)) wb]
    exact this
  · intro w hw
    have := cut.low w hw
    by_cases wa : w = a
    · subst w
      have := tr.loss
      omega
    rw [← tr.off w wa (fun e => hw (e ▸ bx))]
    exact this

/-- A feasible allocation before one unit is raised at b. Its top
witness includes b and excludes the possible donor positions j, W, N.
The slots in N have the old values of G. -/
structure Stock (c x : Row m) (R h k s t : Nat) (u v : Int)
    (W X B N Q : List (Fin m)) (b j : Fin m) : Prop where
  hx : Feasible c R x
  cut : Cut x h s u X
  att : s ∈ X.map x
  inside : b ∈ X
  head : x b = t
  room : t + 1 ≤ c b
  member : b ∈ B
  last : b ∈ Q → B ⊆ Q
  offj : j ∉ X
  offW : ∀ a ∈ W, a ∉ X
  offN : ∀ a ∈ N, a ∉ X
  left : Supports (other c x) k v W
  right : ∀ a y, Feasible c R y → Transfer a b x y →
    a = j ∨ N ≠ [] → AboveN (other c y) k v

namespace Stock

variable (stock : Stock c x R h k s t u v W X B N Q b j)
include stock

theorem no : voteN c h k u v x ≠ true :=
  fun eq => stock.cut.fails (voteN_true.mp eq).1

theorem pay (ha : a = j ∨ a ∈ W ∨ a ∈ N) (pos : 0 < x a) :
    ∃ y, Feasible c R y ∧ Transfer a b x y ∧ Cut y h s (u+1) X ∧
      voteN c h k u v y = true := by
  have ax : a ∉ X := ha.elim (fun e => e ▸ stock.offj)
    (fun h => h.elim (stock.offW a) (stock.offN a))
  have ab : a ≠ b := fun e => ax (e ▸ stock.inside)
  obtain ⟨y,hy,tr⟩ := Batch.move_unit stock.hx ab pos (by rw [stock.head]; exact stock.room)
  have cut := raised_cut stock.cut tr ax stock.inside
  refine ⟨y,hy,tr,cut,voteN_true.mpr ⟨cut.passes,?_⟩⟩
  rcases ha with e | hw | hn
  · exact stock.right a y hy tr (.inl e)
  · exact support_gain stock.left stock.hx hy tr hw
  exact stock.right a y hy tr (.inr (List.ne_nil_of_mem hn))

theorem flip_inside (pos : 0 < x a) (aw : a ∈ W)
    (ix : i ∈ X) (room : x i < c i) (aq : a ∉ Q) (iq : i ∉ Q)
    {rule : Rule m} (seen : Follows rule Q x) :
    OpenAt c R (voteN c h k u v) rule Q := by
  have miss := stock.offW a aw
  obtain ⟨y,hy,tr⟩ := Batch.move_unit stock.hx
    (show a ≠ i from fun e => miss (e ▸ ix)) pos room
  have yes : voteN c h k u v y = true := voteN_true.mpr
    ⟨(raised_cut stock.cut tr miss ix).passes,support_gain stock.left stock.hx hy tr aw⟩
  exact ⟨x,y,stock.hx,hy,fun e => stock.no (e.trans yes),seen,Batch.transfer_agree tr aq iq⟩

theorem flip_outside (pos : 0 < x a) (aw : a ∈ W) (iw : i ∈ W) (peak : x i = s)
    (room : s < c i) (ai : a ≠ i) (aq : a ∉ Q) (iq : i ∉ Q)
    {rule : Rule m} (seen : Follows rule Q x) :
    OpenAt c R (voteN c h k u v) rule Q := by
  obtain ⟨y,hy,tr⟩ := Batch.move_unit stock.hx ai pos (by rw [peak]; exact room)
  have same (w) (hw : w ∈ X) : y w = x w :=
    (tr.off w (fun e => stock.offW a aw (e ▸ hw))
      (fun e => stock.offW i iw (e ▸ hw))).symm
  have first := overtake stock.cut stock.att same (stock.offW i iw)
    (by rw [tr.gain,peak]; omega)
  have yes : voteN c h k u v y = true :=
    voteN_true.mpr ⟨first,support_gain stock.left stock.hx hy tr aw⟩
  exact ⟨x,y,stock.hx,hy,fun e => stock.no (e.trans yes),seen,Batch.transfer_agree tr aq iq⟩

end Stock

end Transfers.Dimension
