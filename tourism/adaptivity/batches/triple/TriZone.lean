import TriUpper
import TriJumpList

/-!
# The pool consisting of p and the movable positions
-/

namespace Transfers.Triple

variable {m R d t : Nat} {c x y z w α : Row m} {u v : Int}
  {E L A W G M Q : List (Fin m)} {p i j a b h : Fin m}
variable {B C U D V X Y : List (Fin m)} {g f : Fin m}

def pool (p : Fin m) (B G : List (Fin m)) := p :: (B ++ G)

theorem cancel_prefix {X Y Z : List Nat} (p : (X ++ Y).Perm (X ++ Z)) : Y.Perm Z := by
  induction X with
  | nil => exact p
  | cons i X ih => exact ih ((List.perm_cons i).mp p)

namespace Roles

variable (r : Roles A α t B C)
include r

theorem count (s : Setup c R d u v E p L) (n : Shape c u E p A W α t) :
    (pool p B (ordinary E A W)).length + C.length = d := by
  have := n.len s
  have := r.lengths n.la
  rw [pool, List.length_cons, List.length_append]
  omega

theorem perm_values (ad : A.Nodup) (nd : D.Nodup) (sub : C ⊆ D) (fixed : Agree C x α)
    (perm : (D.map x).Perm (A.map α)) :
    ((rest D C).map x).Perm (B.map α) := by
  have pc := r.cn ad
  have left := ((detached nd pc sub).map x).trans perm
  have right := ((List.perm_append_comm (l₁ := C) (l₂ := B)).trans r.perm).map α
  have eq := left.trans right.symm
  rw [List.map_append, List.map_append, List.map_congr_left fixed] at eq
  exact cancel_prefix eq

theorem keep_small (ad : A.Nodup) (nd : D.Nodup) (sub : C ⊆ D) (fixed : Agree C x α)
    (perm : (D.map x).Perm (A.map α)) (hi : i ∈ D) (hc : i ∉ C) : x i ≤ t + 1 := by
  have values := r.perm_values ad nd sub fixed perm
  obtain ⟨a,ha,eq⟩ := List.mem_map.mp
    (values.mem_iff.mp (List.mem_map_of_mem (mem_rest.mpr ⟨hi,hc⟩)))
  exact eq ▸ r.movable a ha

theorem keep_large (hc : C ≠ []) (perm : (D.map x).Perm (A.map α))
    (hi : i ∈ D) : t + 1 ≤ x i := by
  obtain ⟨a,ha,eq⟩ := List.mem_map.mp (perm.mem_iff.mp (List.mem_map_of_mem hi))
  exact eq ▸ r.balanced hc a ha

end Roles

namespace Shape

variable (n : Shape c u E p A W α t) (s : Setup c R d u v E p L)
  (r : Roles A α t B C)
include n s

/-- Move one unit to an available tail coordinate to reach failure. -/
theorem fail_row (l : Layout c R v p L A W α t x) :
    ∃ j ∈ L, ∃ z, Feasible c R z ∧ Transfer p j x z ∧ Cross c z 3 u p j A t ∧
      z p = t ∧ Agree E z x := by
  obtain ⟨j,hj,hc⟩ := l.donor
  have xp := l.xp
  have jp := s.lp hj
  obtain ⟨z,hz,tr⟩ := Batch.move_unit l.hx jp.symm (by omega) (by omega)
  have zp : z p = t := by have := tr.loss; omega
  have eq : Agree E z x := (Batch.transfer_agree tr s.mp (s.outside hj)).symm
  have za : Agree A z α := fun i hi => (eq i (n.ae hi)).trans (l.xa i hi)
  refine ⟨j,hj,z,hz,tr,?_,zp,eq⟩
  refine ⟨n.ad, by rw [n.la], n.pa s, fun h => s.outside hj (n.ae h),
    by rw [tr.gain]; omega, zp ▸ n.room, ?_, by simp [zp], Nat.le_of_eq zp.symm, ?_, ?_⟩
  · rw [List.map_congr_left za, zp, Nat.add_comm]
    exact n.cap
  · intro i hi
    rw [za i hi]
    exact n.order i hi
  · intro i ip ia
    by_cases ij : i = j
    · rw [ij, tr.gain]
      omega
    rw [← tr.off i ip ij]
    exact l.small i ip ia

include r

omit s in
theorem in_pool (ge : G ⊆ E) (hi : i ∈ pool p B G) : i = p ∨ i ∈ E := by
  rw [pool, List.mem_cons, List.mem_append] at hi
  exact hi.imp_right (Or.rec (fun h => n.ae (r.ba h)) (fun h => ge h))

theorem clean (nd : G.Nodup) (ge : G ⊆ E) (ga : ∀ i ∈ G, i ∉ A) :
    (pool p B G).Nodup := by
  have sep (i) (hi : i ∈ B) : i ∉ G := fun h => ga i h (r.ba hi)
  refine List.nodup_cons.mpr ⟨?_, append_nd (r.bn n.ad) nd sep⟩
  intro mem
  rcases List.mem_append.mp mem with hb | hg
  · exact n.pa s (r.ba hb)
  · exact s.mp (ge hg)

theorem ready (hj : j ∈ L) (nd : G.Nodup) (ge : G ⊆ E) (ga : ∀ i ∈ G, i ∉ A)
    (za : Agree A z α) : Jump.Pool c z p j A B C G := by
  have hidden (i) (hi : i ∈ L) : i ∉ pool p B G := by
    intro h
    exact (n.in_pool r ge h).elim (s.lp hi) (s.outside hi)
  refine ⟨List.nodup_cons.mpr ⟨hidden j hj,n.clean s r nd ge ga⟩,r.perm,?_,?_,?_⟩
  · intro i hi hm
    have ha := r.ca hi
    simp only [List.mem_cons, List.mem_append] at hm
    rcases hm with rfl | rfl | hb | hg
    · exact s.outside hj (n.ae ha)
    · exact n.pa s ha
    · exact r.bc hb hi
    · exact ga i hg ha
  · intro i hi
    rw [za i (r.ba hi)]
    exact Nat.le_trans (r.movable i hi) n.room
  · intro i hi
    rcases n.in_pool r ge hi with rfl | he
    · exact Nat.le_refl _
    · exact s.high _ he

end Shape

#print axioms Shape.fail_row
#print axioms Shape.ready

end Transfers.Triple
