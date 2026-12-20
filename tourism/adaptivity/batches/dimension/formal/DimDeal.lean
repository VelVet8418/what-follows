import DimLift

/-!
# Ordered roles for movable companions

The block B consists of the recipient, the movable companions K and
the ordinary positions G. In query order their values are K, then a
permutation L of the entries on G, then the old recipient value.
-/

namespace Transfers.Dimension

open Transfers.One

variable {m : Nat} {c z w x y : Row m} {R h k d s : Nat} {u v : Int}
variable {E A Y Z G U W K C B Q D N : List (Fin m)} {i j b : Fin m} {L : List Nat}

structure Deal (c z x : Row m) (R h k s : Nat) (u v : Int)
    (B K C W Q D N X : List (Fin m)) (L : List Nat) (i j b : Fin m) : Prop where
  stock : Stock c x R h k s (z i) u v W X B N Q b j
  assigned : Supplies B Q (K.map z ++ L ++ [z i]) x
  order : inOrder B Q = (D ++ N) ++ [b]
  kd : D.map x = K.map z
  gn : N.map x = L
  fixed : ∀ a ∈ C, a ∈ X ∧ x a = z a
  jq : x j = z j

namespace Solo

variable (sh : Solo c z w R h k d u v E i j A s Y Z G U W)
include sh

private theorem witnesses (pool : Pool c z i j A Y K C B) (hb : b ∈ B)
    (xb : x b = z i) (off : ∀ a, a ∉ B → x a = z a)
    (nG : N.length = G.length) :
    Supports (other c x) k v W ∧
    ∀ a y, Feasible c R y → Transfer a b x y → a = j ∨ N ≠ [] →
      AboveN (other c y) k v := by
  have wy : W ⊆ Y := fun {a} ha => ((sh.parts.w a).mp ha).2.2
  have iw := sh.outsideW.1
  have by' (a) (ay : a ∈ Y) (ai : a ≠ i) : a ≠ b :=
    fun e => pool.avoid a ay ai (e ▸ hb)
  have cb := pool.room b hb
  constructor
  · apply relocate sh.pre.nd sh.pre.len sh.pre.pass wy iw by'
    · unfold other
      omega
    intro a ha ai
    unfold other
    rw [off a (pool.avoid a ha ai)]
    exact Nat.le_refl _
  intro a y _ tr cases
  have dec (e) (eb : e ≠ b) : y e ≤ x e := by
    by_cases ea : e = a
    · subst e
      rw [tr.loss]
      omega
    exact Nat.le_of_eq (tr.off e ea eb).symm
  rcases cases with eq | ne
  · subst a
    have wz : W ⊆ Z := fun {e} he => sh.pre.keep e (wy he) (fun eq => iw (eq ▸ he))
    have away (e) (ez : e ∈ Z) (ei : e ≠ i) : e ∉ B := by
      by_cases ej : e = j
      · exact ej ▸ pool.miss
      exact pool.avoid e (sh.pre.subset e ez ej) ei
    have move : other c w i ≤ other c y b := by
      unfold other
      rw [tr.gain,xb,sh.tr.gain]
      omega
    have rest (e) (ez : e ∈ Z) (ei : e ≠ i) : other c w e ≤ other c y e := by
      have eb : e ≠ b := fun eq => away e ez ei (eq ▸ hb)
      have old := off e (away e ez ei)
      unfold other
      by_cases ej : e = j
      · subst e
        have := tr.loss
        have := sh.tr.loss
        omega
      rw [← tr.off e ej eb,old,sh.tr.off e ej ei]
      exact Nat.le_refl _
    obtain ⟨T,nd,len,_,gt⟩ := relocate sh.pre.nd' sh.pre.len' sh.pre.pass' wz iw
      (fun e ez ei eq => away e ez ei (eq ▸ hb)) move rest
    exact ⟨T,nd,len,gt⟩
  have ng : G ≠ [] := fun eq => ne (List.length_eq_zero_iff.mp (by rw [nG,eq]; rfl))
  have ni := sh.no_i ng
  have le : ∀ e ∈ Y, other c z e ≤ other c y e := by
    intro e ey
    have ei : e ≠ i := fun eq => ni (eq ▸ ey)
    have := dec e (by' e ey ei)
    rw [off e (pool.avoid e ey ei)] at this
    unfold other
    omega
  have := mass_sum_le le
  have := sh.pre.pass
  exact ⟨Y,sh.pre.nd,sh.pre.len,by omega⟩

theorem deal (ch : Choice z i A U K C) (nq : Q.Nodup)
    (perm : L.Perm (G.map z)) :
    ∃ x b D N X, Deal c z x R h k s u v (i :: (K ++ G)) K C W Q D N X L i j b ∧
      ∀ a, a ∉ i :: (K ++ G) → x a = z a := by
  let B := i :: (K ++ G)
  have pool := make_pool sh.st sh.pre sh.parts ch
  have nb : B.Nodup := pool.nd
  have gsize : L.length = G.length := by simpa using perm.length_eq
  have len : B.length = (K.map z ++ L ++ [z i]).length := by simp [B,gsize,Nat.add_assoc]
  obtain ⟨b,T,order,places,last⟩ := last_order nb nq (by simp [B])
  obtain ⟨x,given,values,off⟩ := supply z nb nq len
  have facts : x b = z i ∧ T.map x = K.map z ++ L := by
    have eq : (T ++ [b]).map x = K.map z ++ L ++ [z i] := by
      rw [← order]
      exact given
    simpa using congrArg List.reverse eq
  let D := T.take K.length
  let N := T.drop K.length
  let X := b :: (D ++ C)
  have split : D ++ N = T := List.take_append_drop ..
  have kd : D.map x = K.map z := by
    rw [show D = T.take K.length from rfl,List.map_take,facts.2]
    simp
  have gn : N.map x = L := by
    rw [show N = T.drop K.length from rfl,List.map_drop,facts.2]
    simp
  have nG : N.length = G.length := by
    have := congrArg List.length gn
    simp only [List.length_map] at this
    omega
  have pb : (b :: (D ++ N)).Perm B := by rw [split]; exact places
  have hb := pb.subset List.mem_cons_self
  have subD : D ⊆ B := fun {a} ha => pb.subset (by simp [ha])
  have nd := pb.nodup_iff.mpr nb
  obtain ⟨bm,nd'⟩ := List.nodup_cons.mp nd
  obtain ⟨dn,nn,sep⟩ := List.nodup_append.mp nd'
  have cn := (List.nodup_append.mp (ch.split.nodup_iff.mpr sh.st.jump.nd)).2.1
  have nx : X.Nodup := by
    refine List.nodup_cons.mpr ⟨?_,List.nodup_append.mpr ⟨dn,cn,?_⟩⟩
    · intro e
      exact (List.mem_append.mp e).elim (fun h => bm (by simp [h])) (fun h => pool.fixed b h hb)
    exact fun a ha d hd eq => pool.fixed d hd (eq ▸ subD ha)
  have nxN (a) (ha : a ∈ N) : a ∉ X := by
    have ab : a ≠ b := fun e => bm (by simp [← e,ha])
    have ad : a ∉ D := fun e => sep a e a ha rfl
    have ac : a ∉ C := fun e => pool.fixed a e (pb.subset (by simp [ha]))
    simp [X,ab,ad,ac]
  have away (a) (ab : a ∉ B) (aa : a ∉ A) : a ∉ X := by
    have ne : a ≠ b := fun e => ab (e ▸ hb)
    have ad : a ∉ D := fun e => ab (subD e)
    have ac : a ∉ C := fun e => aa (ch.split.subset (by simp [e]))
    simp [X,ne,ad,ac]
  have xc (a) (ha : a ∈ C) := off a (pool.fixed a ha)
  have capB : (B.map x).sum = (B.map z).sum := by
    rw [values.sum_nat,List.sum_append,List.sum_append,perm.sum_nat]
    simp [B,Nat.add_comm]
  have vals : ((D ++ C).map x).Perm (A.map z) := by
    rw [List.map_append,kd,List.map_congr_left xc]
    simpa only [List.map_append] using ch.split.map z
  have hx : Feasible c R x := by
    refine ⟨?_,(total_eq_of_partial_sum nb off capB).trans sh.st.hz.2⟩
    intro a
    by_cases ab : a ∈ B
    · have mem := values.mem_iff.mp (List.mem_map_of_mem (f := x) ab)
      have le := Nat.le_trans sh.st.jump.room (pool.room a ab)
      rcases List.mem_append.mp mem with old | head
      · rcases List.mem_append.mp old with choose | small
        · obtain ⟨e,he,eq⟩ := List.mem_map.mp choose
          exact Nat.le_trans (eq ▸ ch.bound e he) le
        obtain ⟨e,he,eq⟩ := List.mem_map.mp (perm.subset small)
        obtain ⟨ee,ea,_⟩ := (sh.parts.g e).mp he
        have := sh.st.jump.small e (fun h => sh.st.frame.mi (h ▸ ee)) ea
        have := sh.st.jump.low
        omega
      have := List.mem_singleton.mp head
      omega
    rw [off a ab]
    exact sh.st.hz.1 a
  have low (a) (ha : a ∉ X) : x a ≤ s := by
    by_cases ab : a ∈ B
    · have mem : a ∈ N := by
        rcases List.mem_cons.mp (pb.mem_iff.mpr ab) with e | rest
        · exact False.elim (ha (by simp [X,e]))
        exact (List.mem_append.mp rest).resolve_left (fun e => ha (by simp [X,e]))
      have val : x a ∈ L := gn ▸ List.mem_map_of_mem (f := x) mem
      obtain ⟨e,he,eq⟩ := List.mem_map.mp (perm.subset val)
      obtain ⟨ee,ea,_⟩ := (sh.parts.g e).mp he
      rw [← eq]
      exact sh.st.jump.small e (fun h => sh.st.frame.mi (h ▸ ee)) ea
    rw [off a ab]
    apply sh.st.jump.small a (fun e => ab (e ▸ pool.inc))
    intro aa
    rcases List.mem_append.mp (ch.split.mem_iff.mpr aa) with k | c
    · exact ab (pool.moving k)
    exact ha (by simp [X,c])
  have cut : Cut x h s u X := by
    simpa using
      cut_from_perm (b := 0) sh.st.jump nx vals facts.1 low
  have att : s ∈ X.map x := by
    rw [show X = b :: (D ++ C) from rfl,List.map_cons,facts.1,(vals.cons _).mem_iff]
    exact sh.st.jump.att
  obtain ⟨left,right⟩ := sh.witnesses pool hb facts.1 off nG
  have jx := away j pool.miss sh.st.jump.mj
  have wx (a) (ha : a ∈ W) := away a (sh.avoidW ch a ha) ((sh.parts.w a).mp ha).2.1
  refine ⟨x,b,D,N,X,⟨⟨hx,cut,att,List.mem_cons_self,facts.1,
    Nat.le_trans sh.st.jump.room (pool.room b hb),hb,last,jx,wx,nxN,left,right⟩,
    given,?_,kd,gn,fun a ha => ⟨by simp [X,ha],xc a ha⟩,off j pool.miss⟩,off⟩
  rw [split]
  exact order

end Solo

end Transfers.Dimension
