import TriPair

/-!
# Adding one member of the triple to the reply list

If the witness can absorb t+1 and the residual mass is at most t,
a witness column may be treated as an ordinary position. Two other
witness columns stay zero and can receive an extra unit.
-/

namespace Transfers.Triple

variable {m R d t : Nat} {c x y z w α : Row m} {u v : Int}
  {E L A W G M Q : List (Fin m)} {p i j a b h : Fin m}
variable {B C U D V X Y : List (Fin m)} {g f : Fin m}

namespace Shape
variable (n : Shape c u E p A W α t) (s : Setup c R d u v E p L)
  (r : Roles A α t B C)
include n s r

theorem hidden_w (hj : j ∈ L) (hi : i ∈ W) (away : i ∉ G) :
    i ∉ j :: pool p B G := by
  intro mem
  simp only [pool, List.mem_cons, List.mem_append] at mem
  rcases mem with rfl | rfl | hb | hg
  · exact s.disj (n.we hi) hj
  · exact n.pw s hi
  · exact n.wa hi (r.ba hb)
  · exact away hg

theorem inactive_w (hj : j ∈ L) (hi : i ∈ W) :
    i ∉ j :: pool p B (ordinary E A W) :=
  n.hidden_w s r hj hi (fun h => (mem_ordinary.mp h).2.2 hi)

end Shape

namespace Normal
variable (n : Normal c R u v E p L A W α t) (s : Setup c R d u v E p L)
include s n

theorem enlarge (r : Roles A α t B C) (small : J R u ≤ t) (big : t + 1 ≤ K c v W) :
    False := by
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil W (by intro e; have := n.lw; simp [e] at this)
  let F := ordinary E A W
  let G := a :: F
  have af : a ∉ F := fun h => (mem_ordinary.mp h).2.2 ha
  have clean : G.Nodup := List.nodup_cons.mpr ⟨af,rest_nd s.nd _⟩
  have sub : G ⊆ E := by
    intro k hk
    rcases List.mem_cons.mp hk with rfl | h
    · exact n.we ha
    · exact (mem_ordinary.mp h).1
  have sep (k) (hk : k ∈ G) : k ∉ A := by
    rcases List.mem_cons.mp hk with rfl | h
    · exact n.wa ha
    · exact (mem_ordinary.mp h).2.1
  let w : Row m := fun i => if i = a then J R u else 0
  have sum : (W.map w).sum = J R u := by
    rw [singleton_sum ha n.wd (fun _ _ ne => by simp [w,ne])]
    simp [w]
  have cap (i) (_ : i ∈ W) : w i ≤ t := by unfold w; split <;> omega
  have := s.h_pos n.pos
  obtain ⟨z,l,zw⟩ := n.layout s (n.j_eq s) n.v_lt cap
    (by omega) (by omega) (by omega)
  obtain ⟨j,hj,base,game⟩ := n.play s r l clean sub sep (.inl (by simp [G]))
  let V := j :: pool p B G
  have out (k) (hk : k ∈ W.erase a) : k ∉ V := by
    obtain ⟨ne,hw⟩ := n.wd.mem_erase_iff.mp hk
    exact n.hidden_w s r hj hw (by simp [G,F,ne,hw])
  have apartC (k) (hk : k ∈ W.erase a) : k ∉ C :=
    fun hc => n.wa (List.mem_of_mem_erase hk) (r.ca hc)
  have proof : Plays V base (Reserve c R (voteN c 3 3 u v) V C.length) := by
    apply change_play game
    rintro x y ⟨g,D,e⟩
    have zeros (k) (hk : k ∈ W.erase a) : y k = 0 := by
      obtain ⟨ne,hw⟩ := n.wd.mem_erase_iff.mp hk
      rw [(e.off k (out k hk)).2, zw k hw]
      simp [w,ne]
    have second : AboveN (other c y) 3 v := by
      refine ⟨W,n.wd,n.lw,(witness_iff e.hy n.v_lt).mpr ?_⟩
      rw [Batch.list_mass y ha, zero_sum zeros, Nat.add_zero]
      exact Nat.le_trans (e.movable a (fun h => n.wa ha (r.ca h))) big
    apply e.high_reserve second (r.cn n.ad) (n.wd.erase a) _ out apartC
    · intro k hk
      rw [zeros k hk]
      exact Nat.zero_le t
    · intro k hk
      exact Nat.le_trans n.room (s.high _ (n.we (List.mem_of_mem_erase hk)))
    · rw [List.length_erase_of_mem ha, n.lw]
      have := r.lengths n.la
      omega
  have le := play_lower s.ok proof
  have eq := r.count s n.toShape
  simp only [V,G,F,pool,List.length_cons,List.length_append] at le eq
  omega

end Normal

#print axioms Normal.enlarge

end Transfers.Triple
