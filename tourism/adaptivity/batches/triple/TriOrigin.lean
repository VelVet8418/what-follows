import TriLaws
import TriJump
import TriDeltaCount

/-!
# An original crossing and its fixed companions

C consists of companions in E outside the chosen witness W. D consists
of the remaining companions, all at the separating value t. The original
recipient holds z p, possibly larger than t.
-/

namespace Transfers.Triple

structure Origin {m : Nat} (c : Row m) (R d : Nat) (u v : Int) (E : List (Fin m))
    (p : Fin m) (L : List (Fin m)) (z : Row m) (j : Fin m) (A C D B W : List (Fin m))
    (α : Row m) (t : Nat) : Prop where
  setup : Setup c R d u v E p L
  laws : Laws c R d u v E p L
  hz : Feasible c R z
  donor : j ∈ L
  jump : Cross c z 3 u p j A t
  norm : Normal c R u v E p L B W α t
  pass : v < (↑(W.map (other c z)).sum : Int)
  split : (C ++ D).Perm A
  ce : C ⊆ E
  cw : ∀ i ∈ C, i ∉ W
  out : ∀ i ∈ D, i ∈ W ∨ i ∈ L

variable {m R d t q k : Nat} {c z x y w r α : Row m} {u v : Int}
  {E L A B C D W M Y U V G F Q P X : List (Fin m)} {p i j a b g h : Fin m} {S : List Nat}

theorem original (s : Setup c R d u v E p L) (laws : Laws c R d u v E p L)
    (bd : Batch.Boundary p L i j) (hz : Feasible c R z) (hw : Feasible c R w)
    (tr : Transfer j i z w) (fail : ¬ AboveN z 3 u) (yes : PassN c 3 3 u v w) :
    ∃ A C D B W α t, Origin c R d u v E p L z j A C D B W α t := by
  obtain ⟨A, t, W, B, α, jump, n, pass⟩ := normalize s bd hz hw tr fail yes
  rcases bd with ⟨rfl, hj⟩ | ⟨rfl, hi⟩
  · let C := A.filter (fun k => decide (k ∈ E ∧ k ∉ W))
    have nd : C.Nodup := List.filter_sublist.nodup jump.nd
    have sub : C ⊆ A := List.filter_sublist.subset
    have member (k) (hk : k ∈ C) := of_decide_eq_true (List.mem_filter.mp hk).2
    refine ⟨A,C,rest A C,B,W,α,t,s,laws,hz,hj,jump,n,pass,detached jump.nd nd sub,
      fun {_} hk => (member _ hk).1, fun _ hk => (member _ hk).2, ?_⟩
    intro k hk
    obtain ⟨ha, miss⟩ := mem_rest.mp hk
    by_cases kw : k ∈ W
    · exact .inl kw
    have ke : k ∉ E := fun he => miss (List.mem_filter.mpr ⟨ha, decide_eq_true ⟨he,kw⟩⟩)
    exact .inr ((s.off ke).resolve_left (fun eq => jump.mi (eq ▸ ha)))
  · have := laws.tail_bound n i hi
    have := jump.low
    have := jump.room
    omega

namespace Origin

variable (o : Origin c R d u v E p L z j A C D B W α t)
include o

theorem cd : C.Nodup := (List.nodup_append.mp (o.split.nodup_iff.mpr o.jump.nd)).1
theorem dd : D.Nodup := (List.nodup_append.mp (o.split.nodup_iff.mpr o.jump.nd)).2.1
theorem ca : C ⊆ A := fun {_} h => o.split.subset (List.mem_append_left _ h)
theorem da : D ⊆ A := fun {_} h => o.split.subset (List.mem_append_right _ h)
theorem cl (hc : i ∈ C) : i ∉ L := o.setup.disj (o.ce hc)
theorem wc (hw : i ∈ W) : i ∉ C := fun hc => o.cw i hc hw
theorem wl (hw : i ∈ W) : i ∉ L := o.setup.disj (o.norm.we hw)
theorem pc : p ∉ C := fun h => o.jump.mi (o.ca h)
theorem pw : p ∉ W := o.norm.pw o.setup
theorem k_le : K c v W ≤ t := o.laws.k_le_t o.norm
theorem jk : J R u ≤ K c v W := o.laws.j_le_k o.norm
theorem jt : J R u ≤ t := Nat.le_trans o.jk o.k_le
theorem zw : (W.map z).sum ≤ K c v W := witness_mass o.hz o.pass
theorem length : C.length + D.length = 2 := by
  have := o.jump.len
  have eq := o.split.length_eq
  rw [List.length_append] at eq
  omega

theorem zd (hd : i ∈ D) : z i = t := by
  have := o.jump.high i (o.da hd)
  rcases o.out i hd with hw | hl
  · have := Batch.cell_le_mass z hw
    have := o.zw
    have := o.k_le
    omega
  · have := o.laws.tail_bound o.norm i hl
    have := o.hz.1 i
    omega

theorem cap : (↑((C.map z).sum + D.length * t + z p) : Int) = u := by
  have cap := o.jump.cap
  rw [← (o.split.map z).sum_nat, List.map_append, List.sum_append,
    sum_const z (fun _ h => o.zd h)] at cap
  omega

theorem total_eq : R = (C.map z).sum + D.length * t + (z p + 1) + J R u := by
  have := o.cap
  have := o.norm.j_eq o.setup
  have := o.norm.cap
  omega

theorem outside (he : i ∈ E) (hc : i ∉ C) (hw : i ∉ W) : z i ≤ t := by
  apply o.jump.small i (o.setup.ep he)
  intro ha
  have hd := (List.mem_append.mp (o.split.mem_iff.mpr ha)).resolve_left hc
  exact (o.out i hd).elim hw (o.setup.disj he)

theorem high (he : i ∈ E) : z p + 1 ≤ c i := Nat.le_trans o.jump.room (o.setup.high i he)

theorem eligible {Y : List (Fin m)} (nd : Y.Nodup) (len : Y.length = 3)
    (ye : Y ⊆ E) (yc : ∀ k ∈ Y, k ∉ C) :
    (rest E (C ++ Y)).length + C.length = d - 1 := by
  have clean := append_nd o.cd nd (fun i hi hit => yc i hit hi)
  have sub : C ++ Y ⊆ E := fun {_} h => (List.mem_append.mp h).elim
    (fun hit => o.ce hit) (fun hit => ye hit)
  have := rest_len o.setup.nd clean sub
  rw [List.length_append, len, o.setup.len] at this
  omega

theorem count : (p :: ordinary E C W).length + C.length = d := by
  have := o.eligible o.norm.wd o.norm.lw o.norm.we (fun _ h => o.wc h)
  have := o.setup.three
  rw [List.length_cons, ordinary]
  omega

theorem blocks : Delta.Blocks (p :: ordinary E C W) C W L := by
  have sub (i) (hi : i ∈ p :: ordinary E C W) : i = p ∨ i ∈ E ∧ i ∉ C ∧ i ∉ W :=
    (List.mem_cons.mp hi).imp_right mem_ordinary.mp
  have mp : p ∉ ordinary E C W := fun h => o.setup.mp (mem_ordinary.mp h).1
  refine ⟨List.nodup_cons.mpr ⟨mp,rest_nd o.setup.nd _⟩,o.cd,o.norm.wd,o.setup.ld,?_,?_,?_,
    o.cw,fun _ h => o.cl h,fun _ h => o.wl h⟩
  · intro i hi hc
    exact (sub i hi).elim (fun e => o.pc (e ▸ hc)) (fun h => h.2.1 hc)
  · intro i hi hw
    exact (sub i hi).elim (fun e => o.pw (e ▸ hw)) (fun h => h.2.2 hw)
  · intro i hi hl
    exact (sub i hi).elim (o.setup.lp hl) (fun h => o.setup.disj h.1 hl)

theorem order : ((p :: ordinary E C W) ++ C ++ W ++ L).Perm (List.finRange m) := by
  have h := o.blocks
  have nc := append_nd h.md h.cd h.mc
  have nw := append_nd nc h.wd (fun i hi =>
    (List.mem_append.mp hi).elim (h.mw i) (h.cw i))
  have nl := append_nd nw h.ld (fun i hi =>
    (List.mem_append.mp hi).elim (fun e => (List.mem_append.mp e).elim (h.ml i) (h.cl i)) (h.wl i))
  apply (List.perm_ext_iff_of_nodup nl (List.nodup_finRange _)).mpr
  intro i
  refine ⟨fun _ => List.mem_finRange _, fun _ => ?_⟩
  rcases o.setup.full i with he | rfl | hl
  · by_cases hw : i ∈ W
    · simp [hw]
    by_cases hc : i ∈ C
    · simp [hc]
    simp [he, hc, hw]
  · simp
  · simp [hl]

end Origin

#print axioms original
#print axioms Origin.total_eq

end Transfers.Triple
