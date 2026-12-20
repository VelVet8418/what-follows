import DimMark

/-!
# Paying from the marked column or from G when W is light
-/

namespace Transfers.Dimension

open Transfers.One

variable {m : Nat} {c z w x : Row m} {R h k d s : Nat} {u v : Int}
  {E A Y Z G U W K C B Q D N X : List (Fin m)} {i j b : Fin m} {L : List Nat}

theorem leave_second (nb : B.Nodup) (nu : U.Nodup) (sep : ∀ a ∈ U, a ∉ B)
    (size : d < B.length + U.length) (bound : Q.length ≤ d) (asked : B ⊆ Q) :
    ∃ a ∈ U, a ∉ Q := by
  have nd : (B ++ U).Nodup := List.nodup_append.mpr
    ⟨nb,nu,fun a ha b hb eq => sep b hb (eq ▸ ha)⟩
  obtain ⟨a,ha,aq⟩ := untouched (Q := Q) nd (by rw [List.length_append]; omega)
  exact ⟨a,(List.mem_append.mp ha).resolve_left (fun h => aq (asked h)),aq⟩

namespace Solo

variable (sh : Solo c z w R h k d u v E i j A s Y Z G U W)
include sh

theorem enough (ch : Choice z i A U K C) (nq : Q.Nodup) (bound : Q.length ≤ d)
    (pkt : Deal c z x R h k s u v (i :: (K ++ G)) K C W Q D N X L i j b)
    (asked : W ⊆ Q) (jq : j ∈ Q) :
    ¬ OneFree (i :: (K ++ G)) Q ∧ ∃ a ∈ N, a ∉ Q := by
  have pool := make_pool sh.st sh.pre sh.parts ch
  obtain ⟨nn,sub⟩ := pkt.subset pool.nd nq
  have len : N.length = G.length := by
    have sn := (inOrder_perm pool.nd nq).length_eq
    rw [pkt.order] at sn
    have kd := congrArg List.length pkt.kd
    simp only [List.length_cons,List.length_nil,List.length_append,List.length_map] at sn kd
    omega
  have nj : (j :: W).Nodup := List.nodup_cons.mpr ⟨sh.outsideW.2.1,sh.parts.nw⟩
  have sep (a) (ha : a ∈ j :: W) : a ∉ i :: (K ++ G) := by
    rcases List.mem_cons.mp ha with e | h
    · exact e ▸ pool.miss
    exact sh.avoidW ch a h
  have all : j :: W ⊆ Q := fun {a} h =>
    (List.mem_cons.mp h).elim (fun e => e ▸ jq) (fun h => asked h)
  have := sh.sized.1
  constructor
  · intro paid
    exact spare pool.nd nj sep (by simp only [List.length_cons,List.length_append]; omega)
      bound paid all
  exact leave_second nj nn (fun a ha h => sep a h (sub ha)) (by rw [List.length_cons]; omega)
    bound all

theorem low_charge (ch : Choice z i A U K C) :
    ∃ (L : List Nat) (pay : Rule m), L.Perm (G.map z) ∧
    ∀ {Q x b D N X}, Q.Nodup → Q.length ≤ d →
      Deal c z x R h k s u v (i :: (K ++ G)) K C W Q D N X L i j b →
      ∃ a, (a = j ∨ a ∈ N) ∧ 0 < x a ∧ Charges pay Q a ∧
        (W ⊆ Q → a ∉ Q ∨ ∃ e ∈ N, e ∉ Q ∧ x e = 0) := by
  have pool := make_pool sh.st sh.pre sh.parts ch
  rcases donor_order z G with zero | ⟨L,t,perm,pos⟩
  · refine ⟨G.map z,fun _ a => if a = j then 1 else 0,List.Perm.refl _,?_⟩
    intro Q x b D N X nq bound pkt
    refine ⟨j,.inl rfl,by rw [pkt.jq]; exact sh.st.jump.pos,
      (fun _ _ _ _ => rfl),?_⟩
    intro asked
    by_cases jq : j ∈ Q
    · obtain ⟨a,an,aq⟩ := (sh.enough ch nq bound pkt asked jq).2
      have mem : x a ∈ G.map z := pkt.gn ▸ List.mem_map_of_mem (f := x) an
      obtain ⟨e,eg,eq⟩ := List.mem_map.mp mem
      exact .inr ⟨a,an,aq,eq.symm.trans (zero e eg)⟩
    exact .inl jq
  refine ⟨L ++ [t],markRule (i :: (K ++ G)) j (K.length + L.length),perm,?_⟩
  intro Q x b D N X nq bound pkt
  obtain ⟨a,P,an,xa,order,len⟩ := pkt.last_slot
  obtain ⟨f,roles,early,late,charges⟩ := mark_at pool.nd nq pool.miss order
  rw [len] at charges
  refine ⟨f,roles.elim (fun e => .inl e) (fun e => .inr (e ▸ an)),?_,charges,?_⟩
  · rcases roles with e | e
    · rw [e,pkt.jq]
      exact sh.st.jump.pos
    rw [e,xa]
    exact pos
  intro asked
  left
  intro fq
  have jq : j ∈ Q := roles.elim (fun e => e ▸ fq) early
  obtain ⟨aq,_,short⟩ := two_hidden pool.nd nq order (sh.enough ch nq bound pkt asked jq).1
  rcases roles with eq | eq
  · exact Nat.not_lt_of_ge short (late eq jq)
  exact aq (eq ▸ fq)

end Solo

end Transfers.Dimension
