import DimThin

/-!
# Moving a companion to an unused position

An exchange preserves the failing peak and can only increase each
second-row value away from the new companion.
-/

namespace Transfers.Higher

open Transfers.Dimension

variable {m : Nat} {c z w : Row m} {R h k d s : Nat} {u v : Int}
  {E A Y Z G U W : List (Fin m)} {i j a g : Fin m}

theorem exchange_cells (hz : Feasible c R z) (ag : a ≠ g)
    (afit : z g ≤ c a) (gfit : z a ≤ c g) :
    ∃ x, Feasible c R x ∧ x a = z g ∧ x g = z a ∧
      ∀ t, t ≠ a → t ≠ g → x t = z t :=
  fill_pair (r := z) hz (show [a,g].Nodup by simp [ag]) (List.Perm.refl _)
    (fun _ _ => rfl) (by simp) afit gfit (by simp [Nat.add_comm])

theorem move_companion (hz : Feasible c R z) (jump : Cross c z h u i j A s)
    (aa : a ∈ A) (gi : g ≠ i) (gj : g ≠ j) (ga : g ∉ A) (fit : z a ≤ c g) :
    ∃ x, Feasible c R x ∧ Cross c x h u i j (g :: A.erase a) s ∧
      x i = z i ∧ x j = z j ∧ (∀ t ∈ A.erase a, x t = z t) ∧
      ∀ t, t ≠ g → x t ≤ z t := by
  have ai : a ≠ i := fun eq => jump.mi (eq ▸ aa)
  have aj : a ≠ j := fun eq => jump.mj (eq ▸ aa)
  have ag : a ≠ g := fun eq => ga (eq ▸ aa)
  have low := jump.small g gi ga
  have le := Nat.le_trans low (jump.high a aa)
  obtain ⟨x,hx,xa,xg,off⟩ := exchange_cells hz ag (Nat.le_trans le (hz.1 a)) fit
  have xi := off i ai.symm gi.symm
  have xj := off j aj.symm gj.symm
  have kept (t) (ht : t ∈ A.erase a) : x t = z t := by
    obtain ⟨ne,mem⟩ := jump.nd.mem_erase_iff.mp ht
    exact off t ne (fun eq => ga (eq ▸ mem))
  have vals : ((g :: A.erase a).map x).Perm (A.map z) := by
    rw [List.map_cons,List.map_congr_left kept,xg]
    exact (List.perm_cons_erase aa).symm.map z
  have len := vals.length_eq
  rw [List.length_map,List.length_map] at len
  refine ⟨x,hx,?_,xi,xj,kept,?_⟩
  · refine ⟨List.nodup_cons.mpr ⟨fun e => ga (List.mem_of_mem_erase e),jump.nd.erase a⟩,
      by rw [len]; exact jump.len, ?_, ?_, by rw [xj]; exact jump.pos,
      by rw [xi]; exact jump.room, by rw [xi,vals.sum_nat]; exact jump.cap,
      ?_,by rw [xi]; exact jump.low,?_,?_⟩
    · intro e
      exact (List.mem_cons.mp e).elim gi.symm (fun mem => jump.mi (List.mem_of_mem_erase mem))
    · intro e
      exact (List.mem_cons.mp e).elim gj.symm (fun mem => jump.mj (List.mem_of_mem_erase mem))
    · rw [List.map_cons,xi]
      exact (vals.cons _).mem_iff.mpr jump.att
    · intro t ht
      obtain ⟨b,hb,eq⟩ := List.mem_map.mp (vals.mem_iff.mp (List.mem_map_of_mem (f := x) ht))
      exact eq ▸ jump.high b hb
    · intro t ti out
      by_cases ta : t = a
      · rw [ta,xa]
        exact low
      rw [off t ta (fun e => out (List.mem_cons.mpr (.inl e)))]
      exact jump.small t ti fun hit => out
        (List.mem_cons_of_mem _ ((List.mem_erase_of_ne ta).mpr hit))
  intro t tg
  by_cases ta : t = a
  · rw [ta,xa]
    exact le
  exact Nat.le_of_eq (off t ta tg)

/-- Move external companions until no position of E is outside both
witnesses. The second witness is retained at every step. -/
theorem fill_gaps (short : d < h) (sh : Solo c z w R h k d u v E i j A s Y Z G U W)
    (n : Nat) (bound : G.length ≤ n) :
    ∃ x y B V T L, Solo c x y R h k d u v E i j B s Y V [] T L := by
  induction n generalizing z w A Z G U W with
  | zero =>
    have nil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero bound)
    subst G
    exact ⟨_,_,_,_,_,_,sh⟩
  | succ n ih =>
    by_cases nil : G = []
    · subst G
      exact ⟨_,_,_,_,_,_,sh⟩
    obtain ⟨g,hg⟩ := List.exists_mem_of_ne_nil G nil
    obtain ⟨ge,ga,gy⟩ := (sh.parts.g g).mp hg
    obtain ⟨_,count,cover,fixed⟩ := corner_facts short sh
    have jump := sh.st.jump
    have f := sh.st.frame
    have ye : Y ⊆ E := fun {_} e => cover.subset (List.mem_append.mpr (.inr e))
    obtain ⟨a,aa,au⟩ := untouched (Q := U) jump.nd (by have := jump.len; omega)
    have cap := (f.dom g ge).1
    have gi : g ≠ i := fun eq => f.mi (eq ▸ ge)
    have gj : g ≠ j := fun eq => f.mj (eq ▸ ge)
    have fit : z a ≤ c g := by
      rw [fixed a aa au]
      have := jump.low
      have := jump.room
      omega
    obtain ⟨x,hx,new,_,_,_,off⟩ := move_companion sh.st.hz jump aa gi gj ga fit
    have sta := Arena.mk sh.st.ok hx f new
    obtain ⟨y,hy,tr⟩ := Batch.move_unit hx f.ij.symm new.pos new.room
    have before : v < (↑(Y.map (other c x)).sum : Int) := by
      have le (t) (ty : t ∈ Y) : other c z t ≤ other c x t := by
        have := off t (fun e => gy (e ▸ ty))
        unfold other
        omega
      have := mass_sum_le le
      have := sh.pre.pass
      omega
    have after : v < (↑(Y.map (other c y)).sum : Int) := by
      have same (t) (ty : t ∈ Y) : other c y t = other c x t :=
        congrArg (c t - ·) (tr.off t (fun e => f.mj (e ▸ ye ty))
          (fun e => f.mi (e ▸ ye ty))).symm
      rw [List.map_congr_left same]
      exact before
    have pr : Prior c x y k v E (g :: A.erase a) i j Y Y :=
      ⟨sh.pre.nd,sh.pre.len,before,sh.pre.nd,sh.pre.len,after,
       fun _ ht _ => ht,fun _ ht _ => ht,fun e => False.elim (f.mi (ye e))⟩
    obtain ⟨G',U',W',parts⟩ := parts_exists f.nd (g :: A.erase a) Y
    have fresh : g ∉ G' := fun e => ((parts.g g).mp e).2.1 List.mem_cons_self
    have sub : g :: G' ⊆ G := by
      intro t ht
      rcases List.mem_cons.mp ht with eq | ht
      · exact eq ▸ hg
      obtain ⟨te,miss,ty⟩ := (parts.g t).mp ht
      have ta : t ≠ a := fun e => au ((sh.parts.u a).mpr ⟨e ▸ te,aa,e ▸ ty⟩)
      exact (sh.parts.g t).mpr ⟨te,fun mem => miss
        (List.mem_cons_of_mem _ ((List.mem_erase_of_ne ta).mpr mem)),ty⟩
    have le := (List.nodup_cons.mpr ⟨fresh,parts.ng⟩).length_le_of_subset sub
    apply ih ⟨sta,hy,tr,pr,parts⟩
    rw [List.length_cons] at le
    omega

end Transfers.Higher
