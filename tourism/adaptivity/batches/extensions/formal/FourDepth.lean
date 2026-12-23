import FourAnswer

/-!
# Depth two needs no adaptivity on four columns with rank three

Keep the first query. A single choice of second column works across
all replies. No positivity assumption on the column capacities is needed.
-/
namespace Transfers.Rounds.Four
variable {o d u v : Fin 4} {c : Row 4} {R L K : Nat} {U V : Int}

theorem Frame.free (f : Frame o d u v)
    (run : ∀ z, Seq (reply (Feasible c R) o z) (gate c L K) 1) :
    Free (c o) (c d) (c u) (c v) R L K := by
  intro z w r s sum mass rest block
  have a := block.1.real f sum mass rest
  have b := block.2.1.real f.first sum mass (by omega)
  have e := block.2.2.real f.last.first sum mass (by omega)
  have missing (j : Fin 4) : ∃ x y, Feasible c R x ∧ Feasible c R y ∧ x o = z ∧ y o = z ∧
      x j = y j ∧ gate c L K x = true ∧ gate c L K y ≠ true := by
    rcases f.positions j with eq|eq|eq|eq
    · obtain ⟨x,y,hx,hy,xo,yo,_,yes,no⟩ := a
      exact ⟨x,y,hx,hy,xo,yo,by rw [eq,xo,yo],yes,no⟩
    · exact eq.symm ▸ a
    · exact eq.symm ▸ b
    exact eq.symm ▸ e
  have mixed : ¬Same (reply (Feasible c R) o z) (gate c L K) := by
    intro same
    obtain ⟨x,y,hx,hy,xo,yo,_,yes,no⟩ := a
    exact no ((same x y ⟨hx,xo⟩ ⟨hy,yo⟩).symm.trans yes)
  obtain ⟨j,good⟩ := split_single (d := 0) (run z) mixed
  obtain ⟨x,y,hx,hy,xo,yo,eq,yes,no⟩ := missing j
  exact no ((depth_zero.mp (good (y j)) x y ⟨⟨hx,xo⟩,eq⟩ ⟨⟨hy,yo⟩,rfl⟩).symm.trans yes)

theorem one_choice (run : ∀ z, Seq (reply (Feasible c R) o z) (gate c L K) 1) :
    ∃ i, Sufficient c R (gate c L K) [o,i] := by
  obtain ⟨d,u,v,f,ab,bc⟩ := ordered o c
  rcases choice ab bc (f.free run) with win|win|win
  · exact ⟨d,win.sufficient f⟩
  · exact ⟨u,win.sufficient f.first⟩
  exact ⟨v,win.sufficient f.last.first⟩

private theorem fits {x : Row 4} (total' : total x = R) (pass : AboveN x 3 U) : U < ↑R := by
  obtain ⟨W,nd,_,high⟩ := pass
  have := total_eq_partial_add nd x
  omega

theorem fixed_pair (seq : Seq (Feasible c R) (voteN c 3 3 U V) 2) :
    ∃ i j, Sufficient c R (voteN c 3 3 U V) [i,j] := by
  by_cases same : Same (Feasible c R) (voteN c 3 3 U V)
  · exact ⟨0,1,fun x y hx hy _ => same x y hx hy⟩
  obtain ⟨o,next⟩ := split_single (d := 1) seq same
  have some : ∃ x, Feasible c R x ∧ voteN c 3 3 U V x = true := by
    apply Classical.byContradiction
    intro no
    exact same fun x y hx hy => Bool.eq_iff_iff.mpr
      ⟨fun yes => False.elim (no ⟨x,hx,yes⟩),fun yes => False.elim (no ⟨y,hy,yes⟩)⟩
  obtain ⟨x,hx,yes⟩ := some
  have hi := voteN_true.mp yes
  have one := fits hx.2 hi.1
  have two := fits (other_feasible hx).2 hi.2
  let L := ((R : Int)-U-1).toNat
  let K := ((↑(total c-R) : Int)-V-1).toNat
  have change (y : Row 4) (hy : Feasible c R y) :
      voteN c 3 3 U V y = gate c L K y := gate_eq hy (by unfold L; omega) (by unfold K; omega)
  have switched (z : Nat) : Seq (reply (Feasible c R) o z) (gate c L K) 1 := by
    obtain ⟨T,h⟩ := next z
    exact ⟨T,fun y hy => ⟨(h y hy).1.trans (change y hy.1),(h y hy).2⟩⟩
  obtain ⟨j,ok⟩ := one_choice switched
  refine ⟨o,j,?_⟩
  intro y z hy hz agree
  rw [change y hy,change z hz,ok y z hy hz agree]

theorem no_delay (seq : AdaptiveAtMost c R (voteN c 3 3 U V) 2) :
    AtMost c R (voteN c 3 3 U V) 1 2 := by
  obtain ⟨i,j,h⟩ := fixed_pair (Can.seq (adaptive.mpr seq))
  exact fixed.mpr ⟨[i,j],by simp,h⟩

theorem diagonal (g : Game 4) (st : Stair g.c g.R g.f 2) : False := by
  have win := no_delay (U := (g.u : Int)-1) (V := (g.v : Int)-1) st.1.1
  have := (st.2.1 1 (by decide) (by decide)).2 2 win
  omega

#print axioms fixed_pair
#print axioms no_delay
#print axioms diagonal
end Transfers.Rounds.Four
