import TriAlternative
import TriShortCore

/-!
# The small enlarged pool

One special column always holds zero. The last remaining role holds t+1.
Any companion outside the pool retains its original value.
-/

namespace Transfers.Triple

variable {m R d t : Nat} {c x y z w α : Row m} {u v : Int}
  {E L A W G M Q : List (Fin m)} {p i j a b h k l : Fin m}
variable {B C U D V X Y : List (Fin m)} {g f : Fin m}
variable {P F : List (Fin m)} {S T : List Nat} {q : Nat} {r : Row m}

def shortPool (a p : Fin m) (B : List (Fin m)) := a :: p :: B

def reserved (a b : Fin m) (x : Row m) : Row m := fun i =>
  if i = a ∨ i = b then 0 else x i

structure Duel (c z : Row m) (R : Nat) (u : Int) (M C : List (Fin m)) (a b : Fin m)
    (Q : List (Fin m)) (t : Nat) (x : Row m) (g h : Fin m) (D : List (Fin m)) : Prop where
  hx : Feasible c R x
  cut : One.Cut x 3 t (u+1) (g :: D)
  mg : g ∈ M
  xg : x g = t + 1
  last : g ∈ Q → M ⊆ Q
  mh : h ∈ M
  sp : h = a ∨ h = b
  xh : x h = 0
  fixed : C ⊆ D
  high : ∀ i ∈ C, t + 1 < x i
  inside : ∀ i ∈ g :: D, i ∈ M ∨ i ∈ C
  off : ∀ i, i ∉ M → x i = z i

namespace Shape
variable (n : Shape c u E p A W α t) (s : Setup c R d u v E p L) (roles : Roles A α t B C)
include n s roles

theorem reserved_turn (l : Layout c R v p L A W α t z) (aw : a ∈ W)
    (zero : z a = 0) (opt : Options (shortPool a p B) a b)
    (game : Choice (shortPool a p B) a b (B.map α ++ [t+1]) (reserved a b z) Q r) :
    ∃ g h D, Duel c z R u (shortPool a p B) C a b Q t r g h D := by
  let M := shortPool a p B
  obtain ⟨h,sp,first,play⟩ := game
  obtain ⟨g,U,perm,vals,rg,last⟩ := play.last
  have hm := opt.member sp
  have all : (h :: g :: U).Perm M := (perm.cons h).trans (List.perm_cons_erase hm).symm
  have nd := all.symm.nodup opt.nd
  have gm : g ∈ M := all.subset (by simp)
  have um : U ⊆ M := fun _ hu => all.subset (by simp [hu])
  have mc (i) (hi : i ∈ C) : i ∉ M := by
    intro h
    rcases List.mem_cons.mp h with rfl | e
    · exact n.wa aw (roles.ca hi)
    · exact n.short_fixed s roles hi e
  have outside (i) (hi : i ∉ M) : r i = z i := by
    have ne : ¬ (i = a ∨ i = b) := fun e => hi (opt.member e)
    rw [play.written.2 i (fun h => hi (List.mem_of_mem_erase h))]
    simp [reserved,ne]
  have rh : r h = 0 := by
    rw [play.written.2 h opt.nd.not_mem_erase]
    simp [reserved,sp]
  have rc : Agree C r α := fun i hi => (outside i (mc i hi)).trans (l.xa i (roles.ca hi))
  have zb : Agree B z α := fun i hi => l.xa i (roles.ba hi)
  have score : ((U ++ C).map r).Perm (A.map α) := by
    rw [List.map_append,vals,List.map_congr_left rc,← List.map_append]
    exact roles.perm.map α
  have cover (i) (hi : i ∈ g :: (U ++ C)) : i ∈ M ∨ i ∈ C := by
    rcases List.mem_cons.mp hi with rfl | e
    · exact .inl gm
    · exact (List.mem_append.mp e).imp_left fun e => um e
  have large (i) (hi : i ∈ M) : t+1 ≤ c i := by
    rcases List.mem_cons.mp hi with rfl | e
    · exact Nat.le_trans n.room (s.high i (n.we aw))
    · exact n.short_fit s roles e
  have hr : Feasible c R r := by
    refine ⟨?_,(total_eq_of_partial_sum opt.nd outside ?_).trans l.hx.2⟩
    · intro i
      by_cases hi : i ∈ M
      · have room := large i hi
        rcases List.mem_cons.mp (all.mem_iff.mpr hi) with rfl | e
        · rw [rh]; exact Nat.zero_le _
        rcases List.mem_cons.mp e with rfl | e
        · rw [rg]; exact room
        obtain ⟨k,hk,eq⟩ := List.mem_map.mp
          (show r i ∈ B.map α by rw [← vals]; exact List.mem_map_of_mem e)
        rw [← eq]
        exact Nat.le_trans (roles.movable k hk) room
      rw [outside i hi]
      exact l.hx.1 _
    · rw [← (all.map r).sum_nat]
      simp only [shortPool,List.map_cons,List.sum_cons,rg,rh,zero,l.xp,vals,
        List.map_congr_left zb]
  refine ⟨g,h,U ++ C,hr,?_,gm,rg,?_,hm,sp,rh,fun _ hi => List.mem_append_right _ hi,
    fun i hi => (rc i hi).symm ▸ roles.large i hi,cover,outside⟩
  · have clean : (g :: (U ++ C)).Nodup :=
      append_nd (List.nodup_cons.mp nd).2 (roles.cn n.ad)
        (fun i hi hc => mc i hc (all.subset (List.mem_cons_of_mem _ hi)))
    refine ⟨clean,?_,?_,?_,?_⟩
    · have := score.length_eq
      rw [List.length_map,List.length_map,n.la] at this
      rw [List.length_cons,this]
    · rw [List.map_cons,List.sum_cons,rg,score.sum_nat]
      have := n.cap
      omega
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | e
      · rw [rg]; omega
      obtain ⟨k,hk,eq⟩ := List.mem_map.mp
        (score.mem_iff.mp (List.mem_map_of_mem (f := r) e))
      rw [← eq]; exact n.order k hk
    · intro i hi
      by_cases mem : i ∈ M
      · rcases List.mem_cons.mp (all.mem_iff.mpr mem) with rfl | e
        · rw [rh]; exact Nat.zero_le _
        · exact False.elim (hi (by simpa using
            (show i = g ∨ i ∈ U ∨ i ∈ C from (List.mem_cons.mp e).imp_right Or.inl)))
      rw [outside i mem]
      apply l.small i (fun eq => mem (by simp [M,shortPool,eq]))
      intro ai
      rcases roles.split ai with hb | hc
      · exact mem (by simp [M,shortPool,hb])
      · exact hi (by simp [hc])
  · intro gq i hi
    have sub := last gq
    have hq : h ∈ Q := by
      by_cases e : h = a
      · exact first (.inr (sub ((List.mem_erase_of_ne
          (show b ≠ h by rw [e];exact opt.ne.symm)).mpr opt.right)))
      exact first (.inl (sub ((List.mem_erase_of_ne (Ne.symm e)).mpr opt.left)))
    by_cases ih : i = h
    · exact ih ▸ hq
    · exact sub ((List.mem_erase_of_ne ih).mpr hi)

end Shape

#print axioms Shape.reserved_turn

end Transfers.Triple
