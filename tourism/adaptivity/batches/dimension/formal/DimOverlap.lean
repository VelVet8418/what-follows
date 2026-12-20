import DimThin
import DimSymmetry

/-!
# The second witness is a symmetric block

In the corner case all positions of Y lie before the two endpoints.
A transfer inside Y cannot change the first test at either endpoint.
-/

namespace Transfers.Dimension

open Transfers.One

variable {m : Nat} {c z w x y : Row m} {R h k d s : Nat} {u v : Int}
  {E A Y Z G U W : List (Fin m)} {i j a b : Fin m}

theorem cross_cut (cr : Cross c z h u i j A s) : Cut z h s u (i :: A) := by
  refine ⟨List.nodup_cons.mpr ⟨cr.mi,cr.nd⟩,cr.len,?_,?_,?_⟩
  · rw [List.map_cons,List.sum_cons,cr.cap]
  · intro b hb
    rcases List.mem_cons.mp hb with eq | ha
    · exact eq ▸ cr.low
    exact cr.high b ha
  intro b hb
  rw [List.mem_cons,not_or] at hb
  exact cr.small b hb.1 hb.2

namespace Corner

variable (p : Corner c z w R h k d u v E i j A s Y Z G U W)
include p

theorem cut_plus : Cut w h s (u+1) (i :: A) :=
  raised_cut (cross_cut p.sh.st.jump) p.sh.tr (by simp [p.sh.st.frame.ij.symm,p.sh.st.jump.mj])
    List.mem_cons_self

theorem sameY (a) (ay : a ∈ Y) : z a = w a :=
  p.sh.tr.off a (fun e => p.avoids.2 (e ▸ ay)) (fun e => p.avoids.1 (e ▸ ay))

theorem different : voteN c h k u v z ≠ voteN c h k u v w := by
  have yes : voteN c h k u v w = true := voteN_true.mpr
    ⟨p.cut_plus.passes,Z,p.sh.pre.nd',p.sh.pre.len',p.sh.pre.pass'⟩
  exact fun e => (cross_cut p.sh.st.jump).fails (voteN_true.mp (e.trans yes)).1

theorem interior (which : x = z ∨ x = w) (hy : Feasible c R y)
    (tr : Transfer a b x y) (ay : a ∈ Y) (by' : b ∈ Y) :
    AboveN y h u ↔ AboveN x h u := by
  have hx : Feasible c R x := which.elim (fun e => e ▸ p.sh.st.hz) (fun e => e ▸ p.sh.hw)
  have nd := p.sh.pre.nd
  have len := p.sh.pre.len
  have stable (e : Row m) (he : Feasible c R e) (same : ∀ a ∈ Y, e a = z a) :
      Stable c R (voteN c h k u v) Y e := by
    apply witness_stable nd len _ he
    · have eq : Y.map (other c e) = Y.map (other c z) :=
        List.map_congr_left fun a ha => congrArg (c a - ·) (same a ha)
      rw [eq]
      exact p.sh.pre.pass
    intro m hm n hn
    rw [same m hm]
    have := p.lowY m hm
    have := p.roomY n hn
    omega
  have fixed (a) (ha : a ∈ Y) : x a = z a := by
    rcases which with e | e
    · rw [e]
    rw [e,p.sameY a ha]
  have old : Y.map (other c x) = Y.map (other c z) :=
    List.map_congr_left fun a ha => congrArg (c a - ·) (fixed a ha)
  have gt : v < (↑(Y.map (other c x)).sum : Int) := by rw [old]; exact p.sh.pre.pass
  have new : v < (↑(Y.map (other c y)).sum : Int) := by
    have eq := transfer_sum (Batch.comp_transfer tr hx hy) nd
    rw [ite_eq_left ay,ite_eq_left by'] at eq
    omega
  have sy : Stable c R (voteN c h k u v) Y y := by
    apply witness_stable nd len _ hy new
    intro e ey f fy
    have le := p.lowY e ey
    rw [← fixed e ey] at le
    have := p.roomY f fy
    by_cases eb : e = b
    · subst e
      rw [tr.gain]
      omega
    by_cases ea : e = a
    · subst e
      have := tr.loss
      omega
    rw [← tr.off e ea eb]
    omega
  have eq : voteN c h k u v x = voteN c h k u v y := by
    apply Decidable.byContradiction
    intro diff
    apply block_obstruction p.sh.st.ok nd ay by' tr.distinct
      (stable x hx fixed) sy diff tr.off (by rw [len]; exact (p.lim.short p.sh.st.frame).2)
    intro _
    rcases which with e | e
    · subst x
      exact ⟨w,stable w p.sh.hw (fun a ha => (p.sameY a ha).symm),p.different.symm,
        fun a ha => (p.sameY a ha).symm⟩
    subst x
    exact ⟨z,stable z p.sh.st.hz (fun _ _ => rfl),p.different,p.sameY⟩
  constructor
  · intro pass
    have yes : voteN c h k u v y = true := voteN_true.mpr ⟨pass,Y,nd,len,new⟩
    exact (voteN_true.mp (eq.trans yes)).1
  intro pass
  have yes : voteN c h k u v x = true := voteN_true.mpr ⟨pass,Y,nd,len,gt⟩
  exact (voteN_true.mp (eq.symm.trans yes)).1

theorem common : ∃ a, a ∈ seen Y A := by
  have := p.geometry.1
  exact List.exists_mem_of_ne_nil _ (by intro e; rw [e,List.length_nil] at this; omega)

theorem emptyW (a) (ha : a ∈ W) : z a = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro pos
  obtain ⟨b,meet⟩ := p.common
  obtain ⟨ba,by'⟩ := mem_seen.mp meet
  obtain ⟨ae,aa,ay⟩ := (p.sh.parts.w a).mp ha
  have ai : a ≠ i := fun e => p.sh.st.frame.mi (e ▸ ae)
  have ab : a ≠ b := fun e => aa (e ▸ ba)
  obtain ⟨y,hy,tr⟩ := Batch.move_unit p.sh.st.hz ab pos
    (by rw [p.overlap b meet]; exact p.roomY b by')
  have rise := raised_cut (cross_cut p.sh.st.jump) tr (by simp [ai,aa])
    (List.mem_cons_of_mem _ ba)
  exact (cross_cut p.sh.st.jump).fails ((p.interior (.inl rfl) hy tr ay by').mp rise.passes)

end Corner

end Transfers.Dimension
