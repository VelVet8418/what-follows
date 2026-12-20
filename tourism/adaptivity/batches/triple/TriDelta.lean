import TriDeltaMove

/-!
# The entire residual mass fits in the witness budget

At depth d every trace still has opposite completions. When all large
companions are known the only extra question can be in the witness or
in the tail, and the late schedule makes the required unit available.
-/

namespace Transfers.Triple.Delta

variable {m R t d k q : Nat} {c z w x y r α β γ : Row m} {u v : Int}
  {A E Y B C G D L M U W Q X P : List (Fin m)} {i j g f p a h : Fin m}
  {S T : List Nat}
variable {mode : Mode}

private theorem change_at_depth (s : Setup c R d u v E p L)
    (up : Upper c R d u v E p L) (n : Normal c R u v E p L A W α t)
    (roles : Roles A α t B C) (isPool : M = pool p B (ordinary E A W))
    (table : Table c x R u v E p M C W α t X g)
    (nd : Q.Nodup) (short : Q.length ≤ d) (tr : Trace Q M P D)
    (game : Replay W [K c v W, 0, 0] x Q x)
    (pos : Untouched Q L → 0 < (L.map x).sum)
    (status : Status c x Q M L X d t D.length g) : Change c R u v Q x := by
  have b : Blocks M C W L := by rw [isPool]; exact blocks s n.toShape roles
  have count : M.length + C.length = d := by rw [isPool]; exact roles.count s n.toShape
  have len := tr.length
  have := roles.lengths n.la
  have := n.lw
  have room (h) (hm : h ∈ M) : t + 1 ≤ c h := by
    rw [isPool] at hm
    rcases n.in_pool roles (fun _ e => (mem_ordinary.mp e).1) hm with rfl | he
    · exact n.room
    exact Nat.le_trans n.room (s.high h he)
  cases status with
  | done zero =>
    obtain ⟨h, hw, hq, empty⟩ := hidden_zero game (b.missed tr (by omega))
    by_cases paid : C ⊆ Q
    · have clear := b.clear_tail tr paid (by omega)
      exact table.from_tail b s n roles up hw hq empty clear (pos clear)
    exact table.large roles paid (table.outside_W b hw) hq
      (Nat.le_trans n.room (s.high h (n.we hw)))
  | single free three slack =>
    by_cases seen : W ⊆ Q
    · have perm := perm_subset n.wd nd seen (by have := n.wd.length_le_of_subset seen; omega)
      obtain ⟨h, hl, fit⟩ := Batch.h_donor slack
      have hq : h ∉ Q := fun hit => b.wl h (perm.mem_iff.mpr hit) hl
      exact table.pays free (table.outside_L b hl) hq (by omega) (by omega)
    obtain ⟨h, hw, hq, empty⟩ := hidden_zero game seen
    exact table.to_zero b s n free hw hq empty
  | both free spare =>
    obtain ⟨h, hm, out, hq, low⟩ := spare
    have := room h hm
    exact table.pays free out hq low (by omega)
  | early free one used =>
    obtain ⟨h, hw, hq, empty⟩ := hidden_zero game (b.missed_with_tail tr used (by omega))
    exact table.to_zero b s n free hw hq empty
  | ordinary one spare =>
    obtain ⟨a, am, out, aq, alt⟩ := spare
    by_cases paid : C ⊆ Q
    · obtain ⟨h, hw, hq, empty⟩ := hidden_zero game (b.missed_with_fixed tr paid (by omega))
      rcases alt with clear | ⟨pa, slack⟩
      · exact table.from_tail b s n roles up hw hq empty clear (pos clear)
      exact table.add_to_w b s n roles up hw hq empty out (b.mw _ am) aq pa (.inr slack)
    exact table.large roles paid out aq (room a am)

private theorem impossible (s : Setup c R d u v E p L)
    (up : Upper c R d u v E p L) (n : Normal c R u v E p L A W α t)
    (roles : Roles A α t B C) (plan : Plan c R d u v W L α t q S r w) : False := by
  let M := pool p B (ordinary E A W)
  have b := blocks s n.toShape roles
  have diff (i) (hi : i ∉ L) : r i = w i := (plan.keep i hi).1.trans (plan.keep i hi).2.symm
  have left : Extends (Replay W [K c v W, 0, 0] α) := replay_step n.wd
  have right : Extends (Schedule M L (B.map α ++ S) (d = 3) t q r w) :=
    schedule_step b.md b.ml diff
  obtain ⟨a, ha⟩ := replay_start (S := [K c v W, 0, 0]) α n.wd n.lw
  obtain ⟨y, hy⟩ := start (solo := d = 3) (S := B.map α ++ S) b.md
    (fun _ ok => plan.count s n.toShape roles ok) r w L
  let game := Overlay W (Replay W [K c v W, 0, 0] α)
    (Schedule M L (B.map α ++ S) (d = 3) t q r w)
  have advance : Extends game := Extends.overlay W left right
  have initial : game [] (mix W y a) := ⟨a, y, ha, hy, rfl⟩
  apply obstruction s.ok advance initial
  rintro Q _ nd ⟨x, z, ⟨V, F, tw, vw, _⟩, ⟨P, D, mode, tr, ok, vals, off⟩, rfl⟩ short
  let urow := mix W z x
  have sameW (i) (hi : i ∈ W) : urow i = x i := mix_in _ _ hi
  have game : Replay W [K c v W, 0, 0] urow Q urow :=
    ⟨V, F, tw, by rw [List.map_congr_left (g := x)
      (fun i hi => sameW i (tw.perm.subset hi)), vw], fun _ _ => rfl⟩
  have wval : (W.map urow).Perm [K c v W, 0, 0] := by
    rw [List.map_congr_left sameW]
    exact tw.values vw
  have fixed (k) (hk : k ∈ C) : urow k = α k :=
    (mix_off z x (b.cw k hk)).trans ((off k (fun h => b.mc k h hk)).trans
      (plan.outside mode k (b.cl k hk)))
  have tail : Agree L urow (mode.base r w) := fun k hk =>
    (mix_off z x (fun h => b.wl k h hk)).trans (off k (fun h => b.ml k h hk))
  have sameM (k) (hk : k ∈ P ++ D) : urow k = z k :=
    mix_off z x (b.mw k (tr.perm.subset hk))
  have values : (P ++ D).map urow = B.map α ++ S ++ mode.last t q := by
    rw [List.map_congr_left sameM, vals]
  have pos (fresh : Untouched Q L) : 0 < (L.map urow).sum := by
    rw [List.map_congr_left tail]
    cases mode with
    | late => exact False.elim (ok.2.1 fresh)
    | _ => exact plan.positive
  obtain ⟨g, X, table, status⟩ :=
    build s up n roles plan rfl tr ok values tail fixed wval
  obtain ⟨z', hz', no, agree⟩ :=
    change_at_depth s up n roles rfl table nd short tr game pos status
  exact ⟨urow, z', table.hx, hz', fun eq => no (eq.symm.trans (table.yes n)),
    fun _ _ => rfl, agree⟩

end Transfers.Triple.Delta

namespace Transfers.Triple

variable {m R t d : Nat} {c α : Row m} {u v : Int}
  {A E L W : List (Fin m)} {p : Fin m}

theorem j_le_k (s : Setup c R d u v E p L) (up : Upper c R d u v E p L)
    (n : Normal c R u v E p L A W α t) : J R u ≤ K c v W := by
  apply Nat.le_of_not_gt
  intro deficit
  obtain ⟨β, B, C, normal, roles, _⟩ := n.balance s
  obtain ⟨q, S, r, w, plan⟩ := Delta.prepare s normal deficit
  exact Delta.impossible s up normal roles plan

#print axioms j_le_k

end Transfers.Triple
