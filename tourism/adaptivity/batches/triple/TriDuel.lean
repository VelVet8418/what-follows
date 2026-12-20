import TriEligible
import TriLowerPeak

/-!
# A competing triple when the prefix contains only five earlier columns

Give the entire reserve on the first question in the common pair and
zero on the second. Independently, reserve a zero for the first question
in the two competing positions. After three questions a large donor and
a receiver below t remain available.
-/

namespace Transfers.Triple

variable {m R d t : Nat} {c x y z w α : Row m} {u v : Int}
  {E L A W G M Q : List (Fin m)} {p i j a b h k l : Fin m}
variable {B C U D V X Y : List (Fin m)} {g f : Fin m}
variable {P F : List (Fin m)} {S T : List Nat} {q : Nat} {r : Row m}

namespace Alternative
variable (o : Alternative c R d u v E L W C t p a b)
  (n : Normal c R u v E p L A W α t) (s : Setup c R d u v E p L)
  (roles : Roles A α t B C)
include o n s roles

theorem short_options (small : d = 3) : Options (shortPool a p B) a b := by
  refine ⟨List.nodup_cons.mpr ⟨n.short_w s roles o.aw,n.short_clean s roles⟩,
    List.mem_cons_self,List.mem_cons_of_mem _ ?_,fun e => o.bw (e ▸ o.aw)⟩
  rcases List.mem_cons.mp o.be with rfl | he
  · exact List.mem_cons_self
  by_cases ha : b ∈ A
  · exact List.mem_cons_of_mem _ ((roles.split ha).resolve_right o.bc)
  have := List.length_pos_of_mem (mem_ordinary.mpr ⟨he,ha,o.bw⟩)
  have := n.len s
  omega

theorem short_impossible (small : d = 3) : False := by
  let M := shortPool a p B
  let U := W.erase a
  let q := reserve c R d u L t
  have bound : q ≤ t := Nat.le_trans (n.reserve_le s) (n.k_le_t s)
  obtain ⟨z,l,zero,mass⟩ := n.placed s o.aw bound
  have opt := o.short_options n s roles small
  have ud : U.Nodup := n.wd.erase _
  have len : U.length = 2 := by
    rw [List.length_erase_of_mem o.aw,n.lw]
  have um (i) (hi : i ∈ U) : i ∉ M := by
    obtain ⟨ne,hw⟩ := n.wd.mem_erase_iff.mp hi
    exact fun h => (List.mem_cons.mp h).elim ne (n.short_w s roles hw)
  have uc (i) (hi : i ∈ U) (hc : i ∈ C) :=
    n.wa (List.mem_of_mem_erase hi) (roles.ca hc)
  have mc (i) (hi : i ∈ M) (hc : i ∈ C) : False := by
    rcases List.mem_cons.mp hi with rfl | he
    · exact n.wa o.aw (roles.ca hc)
    exact n.short_fixed s roles hc he
  have cap (i) (hi : i ∈ p :: E) : t ≤ c i := by
    have room := n.room
    rcases List.mem_cons.mp hi with rfl | h
    · omega
    have := s.high i h
    omega
  have high (i) (hi : i ∈ U) : t ≤ c i :=
    cap i (List.mem_cons_of_mem _ (n.we (List.mem_of_mem_erase hi)))
  obtain ⟨j,hj,free⟩ := l.donor
  have jw : j ∉ W := fun h => s.disj (n.we h) hj
  have jm : j ∉ M := fun h => (List.mem_cons.mp h).elim
    (fun e => jw (e ▸ o.aw)) (n.short_l s roles hj)
  have jc : j ∉ C := fun h => s.disj (n.ae (roles.ca h)) hj
  obtain ⟨w,hw⟩ := replay_start z ud (show U.length = [q,0].length from len)
  obtain ⟨r,hr⟩ := opt.start (reserved a b z)
    (show M.length = (B.map α ++ [t+1]).length + 1 by simp [M,shortPool])
  let H := Overlay U (Replay U [q,0] z)
    (Choice M a b (B.map α ++ [t+1]) (reserved a b z))
  have step : Extends H := Extends.overlay U (replay_step ud) opt.step
  apply obstruction s.ok step (show H [] (mix U r w) from ⟨_,_,hw,hr,rfl⟩)
  rintro Q _ _ ⟨r,x,game,choice,rfl⟩ short
  rw [small] at short
  obtain ⟨g,h,D,e⟩ := n.reserved_turn s roles l o.aw zero opt choice
  have away (i) (hi : i ∈ U) : i ∉ g :: D :=
    fun mem => (e.inside i mem).elim (um i hi) (uc i hi)
  have low : ∀ i ∈ U, r i ≤ t := by
    apply perm_bound game.written.1
    intro k hk
    simp at hk
    omega
  have total : (U.map r).sum = q := by rw [game.written.1.sum_nat]; simp
  have feas : Feasible c R (mix U x r) := by
    apply mix_feasible e.hx ud _ (fun i hi => Nat.le_trans (low i hi) (high i hi))
    rw [List.map_congr_left (g := z) (fun i hi => e.off i (um i hi)),total]
    exact mass
  have cut := mix_cut e.cut away low
  have yes : voteN c 3 3 u v (mix U x r) = true := by
    refine voteN_true.mpr ⟨cut.passes,o.zero_pass n s feas ?_ e.sp ?_⟩
    · exact ((game.rebase x).written.1.sum_nat).trans (by simp [q])
    · rw [mix_off _ _ (show h ∉ U from fun hi => um h hi e.mh),e.xh]
  obtain ⟨i,hi,big,iq⟩ := e.donor opt.nd (roles.cn n.ad) mc
    (by simp only [shortPool,List.length_cons]; have := roles.lengths n.la; omega) short
  have hh : h ∈ p :: E := e.sp.elim
    (fun eq => eq.symm ▸ List.mem_cons_of_mem _ (n.we o.aw)) (fun eq => eq.symm ▸ o.be)
  obtain ⟨k,awayK,lo,space,kq⟩ := e.receiver ud len um uc high n.pos (cap _ hh)
    ⟨j,fun h => jw (List.mem_of_mem_erase h),jm,jc,free⟩ short game
  have large : t < mix U x r i := by
    rw [mix_off _ _ (fun h => away _ h hi)]
    exact big
  obtain ⟨y,hy,no,same⟩ := lower_peak feas cut hi large awayK lo space iq kq
  exact ⟨_,y,feas,hy,fun eq => no (voteN_true.mp (eq.symm.trans yes)).1,fun _ _ => rfl,same⟩

end Alternative

#print axioms Alternative.short_impossible

end Transfers.Triple
