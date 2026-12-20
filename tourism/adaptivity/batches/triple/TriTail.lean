import TriDelta
import TriReserveLast

/-!
# No tail entry can hold the raised recipient

Such a position would enlarge the ordinary reply list by one. The
penultimate answer is zero, and the witness triple also has two zeros
after its first reply.
-/

namespace Transfers.Triple

variable {m R d t q k : Nat} {c z x y w r α : Row m} {u v : Int}
  {E L A B C D W M Y U V G F Q P X : List (Fin m)} {p i j a b g h : Fin m} {S : List Nat}

private theorem extra_place (s : Setup c R d u v E p L) (up : Upper c R d u v E p L)
    (n : Normal c R u v E p L A W α t) (roles : Roles A α t B C)
    (md : M.Nodup) (mc : ∀ i ∈ M, i ∉ C) (mw : ∀ i ∈ M, i ∉ W)
    (room : ∀ i ∈ M, t + 1 ≤ c i) (count : M.length + C.length = d + 1) :
    False := by
  let S := B.map α ++ List.replicate (d - 3) 0
  let T := (S ++ [0]) ++ [t + 1]
  let r : Row m := fun i => if i ∈ C then α i else 0
  let game := Overlay W (Replay W [J R u,0,0] r) (Replay M T r)
  have pair := roles.lengths n.la
  have len : M.length = S.length + 2 := by
    have := s.three
    simp only [S,List.length_append,List.length_map,List.length_replicate]
    omega
  have size : M.length = T.length := by simp [T,len]
  obtain ⟨x, hx⟩ := replay_start (S := [J R u,0,0]) r n.wd n.lw
  obtain ⟨y, hy⟩ := replay_start r md size
  have init : game [] (mix W y x) := ⟨x,y,hx,hy,rfl⟩
  have step : Extends game := Extends.overlay _ (replay_step n.wd) (replay_step md)
  apply obstruction s.ok step init
  rintro Q _ _ ⟨a,y,⟨Pw,Dw,tw,vw,_⟩,⟨P,F,tr,vals,off⟩,rfl⟩ short
  let x := mix W y a
  have order : (P ++ F).map x = T := by
    rw [List.map_congr_left (g := y) (fun i hi => mix_off y a (mw i (tr.perm.subset hi)))]
    exact vals
  have stamp : Replay W [J R u,0,0] x Q x := by
    refine ⟨Pw,Dw,tw,?_,fun _ _ => rfl⟩
    rw [List.map_congr_left (g := a) (fun i hi => mix_in y a (tw.perm.subset hi)), vw]
  have cd := roles.cn n.ad
  have cw (i) (hi : i ∈ C) := n.aw _ (roles.ca hi)
  have fixed : Agree C x α := by
    intro i hi
    rw [show x = mix W y a from rfl,mix_off _ _ (cw i hi), off i (fun h => mc i h hi)]
    simp [r,hi]
  have empty (i) (im : i ∉ M) (ic : i ∉ C) (iw : i ∉ W) : x i = 0 := by
    rw [show x = mix W y a from rfl,mix_off _ _ iw,off i im]
    simp [r,ic]
  have wsum : (W.map x).sum = J R u := by simpa using stamp.written.1.sum_nat
  have budget := j_le_k s up n
  have jt := Nat.le_trans budget (up.k_le_t n)
  have wlow (i) (hi : i ∈ W) : x i ≤ t := by
    have := Batch.cell_le_mass x hi
    omega
  obtain ⟨g,U,perm,front,xg,force⟩ := tr.last order
  have gm := perm.mem_iff.mp List.mem_cons_self
  have nd := perm.symm.nodup md
  let V := U.take B.length
  let Z := U.drop B.length
  have eq : V ++ Z = U := List.take_append_drop _ _
  have vb : V.map x = B.map α := by
    rw [List.map_take,front,show B.length = (B.map α).length by simp]
    unfold S
    rw [List.append_assoc,List.take_left]
  have zlow (i) (hi : i ∈ Z) : x i = 0 := by
    have zz : Z.map x = List.replicate (d - 3) 0 ++ [0] := by
      rw [List.map_drop,front,show B.length = (B.map α).length by simp]
      unfold S
      rw [List.append_assoc,List.drop_left]
    have hit := List.mem_map_of_mem (f := x) hi
    rw [zz,List.mem_append] at hit
    exact hit.elim (fun h => (List.mem_replicate.mp h).2) List.mem_singleton.mp
  have vu : V ⊆ U := (List.take_sublist ..).subset
  have vm : V ⊆ M := fun {_} h => perm.subset (List.mem_cons_of_mem _ (vu h))
  have small (i) (ig : i ≠ g) (iv : i ∉ V) (ic : i ∉ C) : x i ≤ t := by
    by_cases iw : i ∈ W
    · exact wlow i iw
    by_cases im : i ∈ M
    · have iu := (List.mem_cons.mp (perm.mem_iff.mpr im)).resolve_left ig
      rw [← eq,List.mem_append] at iu
      rw [zlow _ (iu.resolve_left iv)]
      exact Nat.zero_le _
    rw [empty i im ic iw]
    exact Nat.zero_le _
  have hx : Feasible c R x := by
    constructor
    · intro i
      by_cases im : i ∈ M
      · apply Nat.le_trans _ (room i im)
        by_cases ig : i = g
        · exact Nat.le_of_eq (ig.symm ▸ xg)
        by_cases iv : i ∈ V
        · obtain ⟨h, hb, val⟩ := List.mem_map.mp
            (show x i ∈ B.map α by rw [← vb]; exact List.mem_map_of_mem iv)
          exact val ▸ roles.movable h hb
        exact Nat.le_succ_of_le (small i ig iv (mc i im))
      by_cases ic : i ∈ C
      · rw [fixed _ ic]
        exact n.fit i (roles.ca ic)
      by_cases iw : i ∈ W
      · exact Nat.le_trans (Nat.le_succ_of_le (wlow i iw)) (Nat.le_trans n.room (s.high _ (n.we iw)))
      rw [empty i im ic iw]
      exact Nat.zero_le _
    · have clean := append_nd (append_nd md cd mc) n.wd
        (fun i hi => (List.mem_append.mp hi).elim (mw i) (cw i))
      have zeros (i) (hi : i ∉ M ++ C ++ W) : x i = 0 := by
        simp only [List.mem_append,not_or] at hi
        exact empty i hi.1.1 hi.1.2 hi.2
      have sum : (M.map x).sum = (B.map α).sum + (t + 1) := by
        rw [(tr.values order).sum_nat]
        simp [T,S,List.sum_replicate_nat]
      rw [Batch.total_supported clean zeros]
      simp only [List.map_append,List.sum_append]
      rw [sum,List.map_congr_left fixed,wsum]
      have eq' := (roles.perm.map α).sum_nat
      rw [List.map_append,List.sum_append] at eq'
      have := n.j_eq s
      omega
  have vc := append_nd ((List.take_sublist B.length U).nodup (List.nodup_cons.mp nd).2)
    cd (fun i hi => mc i (vm hi))
  have ga : g ∉ V ++ C := fun hit => (List.mem_append.mp hit).elim
    (fun h => (List.nodup_cons.mp nd).1 (vu h)) (mc _ gm)
  have peak : ((V ++ C).map x).Perm (A.map α) := by
    rw [List.map_append,vb,List.map_congr_left fixed,← List.map_append]
    exact roles.perm.map α
  have cut : One.Cut x 3 t (u + 1) (g :: (V ++ C)) := by
    refine ⟨List.nodup_cons.mpr ⟨ga,vc⟩,?_,?_,?_,?_⟩
    · have := peak.length_eq
      rw [List.length_map,List.length_map,n.la] at this
      rw [List.length_cons,this]
    · rw [List.map_cons,List.sum_cons,peak.sum_nat,xg]
      have := n.cap
      omega
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hit
      · omega
      obtain ⟨j,hj,val⟩ := List.mem_map.mp (peak.mem_iff.mp (List.mem_map_of_mem hit))
      exact val ▸ n.order _ hj
    · intro i hi
      simp only [List.mem_cons,List.mem_append,not_or] at hi
      exact small i hi.1 hi.2.1 hi.2.2
  have yes : voteN c 3 3 u v x = true := voteN_true.mpr
    ⟨cut.passes,W,n.wd,n.lw,(witness_iff hx n.v_lt).mpr (by omega)⟩
  have recipient : ∃ h, h ∉ Q ∧ x h = 0 ∧ t ≤ c h := by
    by_cases seen : W ⊆ Q
    · have paid := Delta.bill tr md n.wd mw seen
      have := n.lw
      have le : P.length ≤ S.length := by omega
      have zero : 0 ∈ F.map x := by
        rw [(Trace.pieces order).2]
        simp only [T,List.append_assoc]
        rw [List.drop_append_of_le_length le]
        simp
      obtain ⟨h, hf, val⟩ := List.mem_map.mp zero
      exact ⟨h, tr.free _ hf, val, Nat.le_of_succ_le (room _ (tr.hidden hf))⟩
    obtain ⟨h,hw,hq,zero⟩ := Delta.hidden_zero stamp seen
    exact ⟨h,hq,zero,Nat.le_of_succ_le (Nat.le_trans n.room (s.high _ (n.we hw)))⟩
  obtain ⟨h,hq,zero,limit⟩ := recipient
  have pos := n.pos
  have out : h ∉ g :: (V ++ C) := fun hit => by have := cut.high _ hit; omega
  obtain ⟨i, hit, iq, high⟩ : ∃ i ∈ g :: (V ++ C), i ∉ Q ∧ t < x i := by
    by_cases known : g ∈ Q
    · have unpaid : ¬C ⊆ Q := by
        intro paid
        have sub : M ++ C ⊆ Q := fun {_} e => (List.mem_append.mp e).elim
          (fun h => force known h) (fun h => paid h)
        have := (append_nd md cd mc).length_le_of_subset sub
        rw [List.length_append] at this
        omega
      obtain ⟨i,ic,iq⟩ : ∃ i ∈ C, i ∉ Q := by
        apply Classical.byContradiction
        intro none
        exact unpaid fun {_} hit => Decidable.byContradiction fun miss => none ⟨_,hit,miss⟩
      have := roles.large _ ic
      rw [← fixed i ic] at this
      exact ⟨i, List.mem_cons_of_mem _ (List.mem_append_right _ ic), iq, by omega⟩
    exact ⟨g,List.mem_cons_self,known,by omega⟩
  obtain ⟨z,hz,no,same⟩ := One.restore hx cut hit high out (by omega) limit iq hq
  exact ⟨x,z,hx,hz,fun eq => no (voteN_true.mp (eq.symm.trans yes)).1, fun _ _ => rfl,same⟩

theorem tail_bound (s : Setup c R d u v E p L) (up : Upper c R d u v E p L)
    (n : Normal c R u v E p L A W α t) (i : Fin m) (hi : i ∈ L) : c i ≤ t := by
  apply Nat.le_of_not_gt
  intro big
  obtain ⟨β,B,C,normal,roles,_⟩ := n.balance s
  have b := Delta.blocks s normal.toShape roles
  have miss : i ∉ pool p B (ordinary E A W) := fun hit => b.ml _ hit hi
  apply extra_place s up normal roles (List.nodup_cons.mpr ⟨miss,b.md⟩)
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | hit
    · exact fun hc => b.cl _ hc hi
    exact b.mc a hit
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | hit
    · exact fun hw => b.wl _ hw hi
    exact b.mw a hit
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | hit
    · exact big
    rcases normal.in_pool roles (fun _ h => (mem_ordinary.mp h).1) hit with rfl | he
    · exact normal.room
    exact Nat.le_trans normal.room (s.high a he)
  · have := roles.count s normal.toShape
    rw [List.length_cons]
    omega

#print axioms tail_bound

end Transfers.Triple
