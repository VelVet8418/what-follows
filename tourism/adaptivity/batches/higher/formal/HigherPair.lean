import HigherPacking

/-!
# One-column exchanges between the two sets in the prefix
-/

namespace Transfers.Higher

open Transfers.Dimension Transfers.One

variable {m : Nat}

def packedRule (S : List (Fin m)) (j : Fin m) (r : Rule m) : Rule m :=
  fun P i => if i ∈ S then r P i else if i = j then 1 else 0

variable {c z x : Row m} {R h k d : Nat} {u v : Int}
  {O Y T S A : List (Fin m)} {w a j : Fin m} {r t : Rule m}

theorem packed_pair (A : List (Fin m)) (j) (agree : compatible a w r t) :
    compatible a w (packedRule (a :: A) j r) (packedRule (w :: A) j t) := by
  intro P i ma mw
  have ia : i ≠ a := fun e => ma (by simp [e])
  have iw : i ≠ w := fun e => mw (by simp [e])
  simp [packedRule,ia,iw,agree P i ma mw]

namespace Critical

variable (p : Critical c z R h k d u v O Y w)
include p

theorem wo : w ∉ O := fun e => p.sep w e p.wy

theorem support_cut (hx : Feasible c R x) (nd : S.Nodup) (len : S.length = h)
    (live : ∀ a ∈ S, 0 < x a) (off : ∀ i, i ∉ S → x i = 0) : Cut x h 1 (u+1) S := by
  refine ⟨nd,len,?_,live,fun a ha => by rw [off a ha]; decide⟩
  rw [← Compact.supported nd off,hx.2,p.first]

theorem paid (nd : S.Nodup) (len : S.length = d) (js : j ∉ S)
    (nt : T.Nodup) (tl : T.length = k) (jt : j ∉ T) (sep : ∀ a ∈ S, a ∉ T)
    (cap : v < (↑(T.map c).sum : Int)) (pack : Packing c (R-1) S r) :
    Requires c R (voteN c h k u v) d S (packedRule S j r) := by
  intro Q nq bound miss
  obtain ⟨x,sum,bounds,⟨a,sa,aq,two⟩,answers⟩ := pack Q nq miss
  obtain ⟨y,hy,same,yj,off⟩ := put_one (R := R) nd (fun a ha => (bounds a ha).2)
    js (p.pos j) (by have := p.enough; omega)
  have live (i) (hi : i ∈ j :: S) : 0 < y i := by
    rcases List.mem_cons.mp hi with eq | hs
    · rw [eq,yj]; decide
    rw [← same i hs]
    exact (bounds i hs).1
  have zero (i) (hi : i ∉ j :: S) : y i = 0 := by
    simp only [List.mem_cons,not_or] at hi
    exact off i hi.2 hi.1
  have cut := p.support_cut hy (List.nodup_cons.mpr ⟨js,nd⟩)
    (by rw [List.length_cons,len,p.rank]) live zero
  have out (i) (it : i ∈ T) : i ∉ j :: S := fun e =>
    (List.mem_cons.mp e).elim (fun eq => jt (eq ▸ it)) (fun h => sep i h it)
  have right (i) (it : i ∈ T) : other c y i = c i := by
    unfold other
    rw [zero i (out i it),Nat.sub_zero]
  have yes : voteN c h k u v y = true :=
    voteN_true.mpr ⟨cut.passes,T,nt,tl,by rw [List.map_congr_left right]; exact cap⟩
  have run : Follows (packedRule S j r) Q y := by
    intro P i L eq
    unfold packedRule
    by_cases si : i ∈ S
    · rw [ite_eq_left si,← same i si,answers P i L eq si]
    rw [ite_eq_right si]
    by_cases ij : i = j
    · simp [ij,yj]
    simp [ij,off i si ij]
  obtain ⟨b,bt,bq⟩ := untouched (Q := Q) nt
    (by rw [tl]; have := p.short; have := p.ranks; omega)
  have yb := zero b (out b bt)
  exact drop_at_cut hy cut yes run
    ⟨a,List.mem_cons_of_mem _ sa,aq,by rw [← same a sa]; exact two⟩
    ⟨b,out b bt,bq,by omega,by rw [yb]; exact p.pos b⟩

theorem shifted (ao : a ∈ O) (near : c w ≤ c a+1) : c w < z a := by
  apply Nat.lt_of_not_ge
  intro fit
  let A := O.erase a
  have nd : A.Nodup := p.nd.erase a
  have fresh : a ∉ A := p.nd.not_mem_erase
  have outside : w ∉ A := fun e => p.wo (List.mem_of_mem_erase e)
  have len : A.length+1=d := (List.perm_cons_erase ao).length_eq.symm.trans p.ol
  have lim (i) (hi : i ∈ O) : 2 ≤ c i :=
    p.large i (List.mem_append.mpr (.inl hi))
  have enough := p.enough
  have one := p.sum
  rw [cut_sum ao z] at one
  have more : (A.map z).sum ≤ (A.map c).sum :=
    mass_sum_le (fun i hi => (p.limits i (List.mem_of_mem_erase hi)).2)
  have za := (p.limits a ao).2
  have n1 : R-1 ≤ c a + (A.map c).sum := by unfold A at *; omega
  have n2 : R-1 ≤ c w + (A.map c).sum := by unfold A at *; omega
  obtain ⟨r,t,left,right,agree⟩ := two_packs nd fresh outside
    (fun i hi => lim i (List.mem_of_mem_erase hi)) (lim _ ao)
    (by have := p.three; omega) n1 n2 (by omega)
  obtain ⟨j,jo,jy⟩ := p.tail
  have ay := p.sep a ao
  have aw : a ≠ w := fun e => ay (e.symm ▸ p.wy)
  let T := a :: Y.erase w
  have nt : T.Nodup := List.nodup_cons.mpr
    ⟨fun e => ay (List.mem_of_mem_erase e),p.yd.erase w⟩
  have tl : T.length = k := (List.perm_cons_erase p.wy).length_eq.symm.trans p.yl
  have jt : j ∉ T := fun e => (List.mem_cons.mp e).elim
    (fun eq => jo (eq.symm ▸ ao)) (fun h => jy (List.mem_of_mem_erase h))
  have jw : j ∉ w :: A := fun e => (List.mem_cons.mp e).elim
    (fun eq => jy (eq.symm ▸ p.wy)) (fun h => jo (List.mem_of_mem_erase h))
  have cap := p.second
  have sub : a :: A ⊆ O := (List.perm_cons_erase ao).symm.subset
  apply duel p.ok nd len fresh outside aw (packed_pair A j agree)
  · exact p.paid (List.nodup_cons.mpr ⟨fresh,nd⟩) len (fun e => jo (sub e))
      p.yd p.yl jy (fun i hi => p.sep i (sub hi)) (by omega) left
  apply p.paid (List.nodup_cons.mpr ⟨outside,nd⟩) len jw nt tl jt _ _ right
  · intro i hi it
    rcases List.mem_cons.mp hi with e | ia
    · subst i
      exact (List.mem_cons.mp it).elim aw.symm p.yd.not_mem_erase
    exact (List.mem_cons.mp it).elim (fun e => fresh (e ▸ ia))
      (fun e => p.sep _ (List.mem_of_mem_erase ia) (List.mem_of_mem_erase e))
  unfold T
  rw [List.map_cons,List.sum_cons]
  rw [cut_sum p.wy c] at cap
  omega

end Critical

#print axioms Critical.shifted

end Transfers.Higher
