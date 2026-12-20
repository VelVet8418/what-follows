import BCommonMoves

/-!
# A large tail column would permit one more question

Use a fixed companion if it does not fit in every variable column.
Otherwise the first variable answer takes the companion role. In
both cases the two last positions get zero and t+1, in that order.
-/

namespace Transfers.Batch

variable {m : Nat} {c x y z r : Row m} {R d A t : Nat} {u v : Int}
  {E L M D C Q W : List (Fin m)} {p i j a b h : Fin m}

namespace Common

/-- D also includes the initial companion if that entry is not movable.
C contains all the still unqueried variable places, in completion order.
Q contains precisely the positions on which agreement is required. -/
private theorem resolve (s : Setup c R d u v E p L)
    (n : Normal c R u v E p L a b h A t) {P : List Nat}
    (sum : P.sum = J R u) (narrow : ∀ q ∈ P, q ≤ t)
    (nd : (D ++ C).Nodup)
    (vals : (D ++ C).map x = A :: (P ++ [0, t + 1]))
    (off : ∀ k, k ∉ D ++ C → x k = 0) (fit : ∀ k ∈ D ++ C, x k ≤ c k)
    (mb : b ∉ D ++ C) (mh : h ∉ D ++ C)
    (free : ∀ k ∈ C, k ∉ Q)
    (spare : C.length ≤ 1 → ∃ w, w ∉ D ++ C ∧ w ∉ Q)
    (fixed : C.length = 0 → t + 1 < A ∧ a ∉ Q ∧ ∃ U, D ++ C = a :: U) :
    ∃ y, Feasible c R x ∧ Feasible c R y ∧ vote c u v x ≠ vote c u v y ∧ Agree Q x y := by
  have hx : Feasible c R x := by
    constructor
    · intro k
      by_cases hk : k ∈ D ++ C
      · exact fit k hk
      rw [off k hk]
      exact Nat.zero_le _
    · rw [supported_sum nd off, vals, List.sum_cons, List.sum_append, sum]
      have := n.j_eq s
      simp only [List.sum_cons, List.sum_nil]
      omega
  have roles : ∃ (g : Fin m) (S : List (Fin m)) (f l : Fin m),
      D ++ C = g :: (S ++ [f,l]) ∧ x g = A ∧ S.map x = P ∧ x f = 0 ∧ x l = t + 1 := by
    cases eq : D ++ C with
    | nil => rw [eq] at vals; simp at vals
    | cons g T =>
      rw [eq, List.map_cons, List.cons.injEq] at vals
      obtain ⟨S, f, l, tail, ps, xf, xl⟩ := peel vals.2
      exact ⟨g, S, f, l, by rw [tail], vals.1, ps, xf, xl⟩
  obtain ⟨g, S, f, l, eq, xg, ps, xf, xl⟩ := roles
  have gl : g ≠ l := by
    rw [eq] at nd
    exact fun e => (List.nodup_cons.mp nd).1 (by simp [e])
  have small : ∀ k, k ≠ g → k ≠ l → x k ≤ t := by
    intro k kg kl
    by_cases hk : k ∈ D ++ C
    · rw [eq, List.mem_cons, List.mem_append, List.mem_cons, List.mem_singleton] at hk
      rcases hk.resolve_left kg with ks | kf
      · exact narrow (x k) (by rw [← ps]; exact List.mem_map_of_mem ks)
      · rw [kf.resolve_right kl, xf]
        exact Nat.zero_le _
    · rw [off k hk]
      exact Nat.zero_le _
  have order := n.order
  have pos := n.pos
  have cap := n.cap
  have yes : vote c u v x = true := by
    refine vote_true.mpr ⟨⟨g, l, gl, by omega⟩, ⟨b, h, n.bh, ?_⟩⟩
    simpa only [other, off b mb, off h mh, Nat.sub_zero] using n.v_lt
  suffices ∃ y, Feasible c R y ∧ vote c u v x ≠ vote c u v y ∧ Agree Q x y by
    obtain ⟨y, hy, diff, agree⟩ := this
    exact ⟨y, hx, hy, diff, agree⟩
  by_cases empty : C.length = 0
  · obtain ⟨large, aq, U, first⟩ := fixed empty
    have ga : g = a := (List.cons.inj (eq.symm.trans first)).1
    obtain ⟨w, missing, unasked⟩ := spare (by omega)
    apply give_zero (a := l) (i := g) s.pos hx yes gl.symm (by omega) (by omega)
      (by omega) _ (off w missing) (by omega) (ga ▸ aq) unasked
    intro k kl kg
    have := small k kg kl
    omega
  have lq : l ∉ Q := by
    have last : D ++ C = (g :: (S ++ [f])) ++ [l] := by
      rw [eq, List.cons_append, List.append_assoc]
      rfl
    exact free l (hidden last (by simp; omega) List.mem_cons_self)
  have target : ∃ w, x w = 0 ∧ w ∉ Q := by
    by_cases two : 2 ≤ C.length
    · have last : D ++ C = (g :: S) ++ [f,l] := eq
      exact ⟨f, xf, free f (hidden last two List.mem_cons_self)⟩
    obtain ⟨w, missing, unasked⟩ := spare (by omega)
    exact ⟨w, off w missing, unasked⟩
  obtain ⟨w, xw, wq⟩ := target
  apply give_zero (a := g) (i := l) s.pos hx yes gl (by omega) (by omega)
    (by omega) _ xw (by omega) lq wq
  intro k kg kl
  have := small k kg kl
  omega

private theorem protected_places (nd : M.Nodup) (loc : (D ++ C).Perm M)
    (outside : ∀ k ∈ Q, k ∉ M) (mb : b ∉ M) (mh : h ∉ M) (bh : b ≠ h)
    (budget : D.length + Q.length ≤ M.length) :
    (∀ k ∈ C, k ∉ D ++ Q) ∧
    (C.length ≤ 1 → ∃ w, (w = b ∨ w = h) ∧ w ∉ D ++ Q) := by
  have dis := (List.nodup_append.mp (loc.nodup_iff.mpr nd)).2.2
  constructor
  · intro k kc ask
    rcases List.mem_append.mp ask with kd | kq
    · exact dis k kd k kc rfl
    · exact outside k kq (loc.mem_iff.mp (List.mem_append.mpr (.inr kc)))
  · intro last
    have sz := loc.length_eq
    rw [List.length_append] at sz
    have only : Q.length ≤ 1 := by omega
    have miss : b ∉ Q ∨ h ∉ Q := by
      by_cases bq : b ∈ Q
      · right
        intro hq
        have sub : [b,h] ⊆ Q := by
          intro k hk
          simp at hk
          rcases hk with rfl | rfl <;> assumption
        have len := (show [b,h].Nodup by simp [bh]).length_le_of_subset sub
        simp at len
        omega
      exact .inl bq
    have hidden (w : Fin m) (wm : w ∉ M) (wq : w ∉ Q) : w ∉ D ++ Q := by
      intro ask
      exact wm (loc.mem_iff.mp (List.mem_append.mpr
        (.inl ((List.mem_append.mp ask).resolve_right wq))))
    rcases miss with bq | hq
    · exact ⟨b, .inl rfl, hidden b mb bq⟩
    · exact ⟨h, .inr rfl, hidden h mh hq⟩

private theorem tail_budget (s : Setup c R d u v E p L)
    (n : Normal c R u v E p L a b h A t)
    (cost : J R u ≤ t) (nd : M.Nodup) (len : M.length = d)
    (ma : a ∉ M) (mb : b ∉ M) (mh : h ∉ M) (room : ∀ k ∈ M, t + 1 ≤ c k) : False := by
  let P := J R u :: List.replicate (d - 3) 0
  have ps : P.sum = J R u := by simp [P, List.sum_replicate_nat]
  have narrow : ∀ q ∈ P, q ≤ t := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hz
    · exact cost
    have := (List.mem_replicate.mp hz).2
    omega
  let V := P ++ [0, t + 1]
  have vl : V.length = d := by
    have := s.three
    simp only [V, P, List.length_append, List.length_cons, List.length_nil, List.length_replicate]
    omega
  have ordinary : ∀ q ∈ V, q ≤ t + 1 := by
    intro q hq
    rcases List.mem_append.mp hq with hp | ht
    · exact Nat.le_succ_of_le (narrow q hp)
    simp at ht
    omega
  have force : d + 1 ≤ d := by
    by_cases mobile : A ≤ t + 1
    · have ext := List.nodup_cons.mpr ⟨ma, nd⟩
      apply schedule_values (L := A :: V) (z := fun _ => 0) s.ok ext (by simp [len, vl])
      intro D C Q loc outside short x vals off
      have mb' : b ∉ a :: M := by simp [n.ab.symm, mb]
      have mh' : h ∉ a :: M := by simp [n.ah.symm, mh]
      obtain ⟨free, spare⟩ := protected_places ext loc outside mb' mh' n.bh
        (by rw [List.length_cons, len]; omega)
      have fit : ∀ k ∈ D ++ C, x k ≤ c k := by
        intro k hk
        have rv : x k ∈ A :: V := vals ▸ List.mem_map_of_mem hk
        have bound : x k ≤ t + 1 := by
          rcases List.mem_cons.mp rv with e | hv
          · rw [e]
            exact mobile
          exact ordinary _ hv
        rcases List.mem_cons.mp (loc.mem_iff.mp hk) with rfl | km
        · exact Nat.le_trans bound (Nat.le_trans n.room (s.high _ n.ha))
        · exact Nat.le_trans bound (room k km)
      have clear : b ∉ D ++ C := fun e => mb' (loc.mem_iff.mp e)
      have clear' : h ∉ D ++ C := fun e => mh' (loc.mem_iff.mp e)
      have use := resolve s n ps narrow (loc.nodup_iff.mpr ext) vals
        (fun k hk => off k (fun e => hk (loc.mem_iff.mpr e))) fit clear clear' free
      have sz := loc.length_eq
      rw [List.length_append, List.length_cons, len] at sz
      have pick : C.length ≤ 1 → ∃ w, w ∉ D ++ C ∧ w ∉ D ++ Q := by
        intro one
        obtain ⟨w, hw, miss⟩ := spare one
        exact ⟨w, by rcases hw with rfl | rfl <;> assumption, miss⟩
      obtain ⟨y, hx, hy, flip, agree⟩ := use pick (by intro zero; omega)
      exact ⟨x, y, hx, hy, flip, fun _ _ => rfl, agree⟩
    · let base : Row m := fun k => if k = a then A else 0
      apply schedule_values (L := V) (z := base) s.ok nd (len.trans vl.symm)
      intro D C Q loc outside short x vals off
      obtain ⟨free, spare⟩ := protected_places nd loc outside mb mh n.bh (by omega)
      have xa : x a = A := by simp [off a ma, base]
      have ext := (loc.cons a).nodup_iff.mpr (List.nodup_cons.mpr ⟨ma, nd⟩)
      have full : ((a :: D) ++ C).map x = A :: (P ++ [0, t + 1]) := by
        rw [List.cons_append, List.map_cons, xa, vals]
      have zero : ∀ k, k ∉ (a :: D) ++ C → x k = 0 := by
        intro k hk
        rw [List.cons_append, List.mem_cons, not_or] at hk
        rw [off k (fun e => hk.2 (loc.mem_iff.mpr e))]
        simp [base, hk.1]
      have fit : ∀ k ∈ (a :: D) ++ C, x k ≤ c k := by
        intro k hk
        rw [List.cons_append, List.mem_cons] at hk
        rcases hk with rfl | hk
        · exact xa ▸ n.fit
        have rv : x k ∈ V := vals ▸ List.mem_map_of_mem hk
        exact Nat.le_trans (ordinary _ rv) (room k (loc.mem_iff.mp hk))
      have clear : b ∉ (a :: D) ++ C := by
        rw [List.cons_append, List.mem_cons, not_or]
        exact ⟨n.ab.symm, fun e => mb (loc.mem_iff.mp e)⟩
      have clear' : h ∉ (a :: D) ++ C := by
        rw [List.cons_append, List.mem_cons, not_or]
        exact ⟨n.ah.symm, fun e => mh (loc.mem_iff.mp e)⟩
      have pick : C.length ≤ 1 → ∃ w, w ∉ (a :: D) ++ C ∧ w ∉ D ++ Q := by
        intro one
        obtain ⟨w, hw, miss⟩ := spare one
        exact ⟨w, by rcases hw with rfl | rfl <;> assumption, miss⟩
      have sz := loc.length_eq
      rw [List.length_append, len] at sz
      have hiddenA (zero : C.length = 0) : t + 1 < A ∧ a ∉ D ++ Q ∧
          ∃ U, (a :: D) ++ C = a :: U := by
        have empty : Q = [] := List.eq_nil_of_length_eq_zero (by omega)
        have ad : a ∉ D := fun e => ma (loc.mem_iff.mp (List.mem_append.mpr (.inl e)))
        exact ⟨by omega, by simp [empty, ad], _, rfl⟩
      obtain ⟨y, hx, hy, flip, agree⟩ := resolve s n ps narrow ext full zero fit
        clear clear' free pick hiddenA
      exact ⟨x, y, hx, hy, flip, fun _ _ => rfl, agree⟩
  omega

end Common

/-- An additional tail position with room for t+1 units would enlarge
the schedule and force more than d questions. -/
theorem small_tail (s : Setup c R d u v E p L) (bounds : Bounds c R u v E p L)
    (n : Normal c R u v E p L a b h A t) : ∀ i ∈ L, c i ≤ t := by
  intro i hi
  apply Nat.le_of_not_gt
  intro extra
  let G := rest E a b h
  have gp : p ∉ G := fun e => s.mp ((mem_rest s.nd).mp e).1
  have gi : i ∉ G := fun e => s.outside hi ((mem_rest s.nd).mp e).1
  have nd : (p :: i :: G).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨(s.lp hi).symm, gp⟩, gi, rest_nd s.nd a b h⟩
  have outside (k) (hk : k ∈ E) (no : k ∉ G) : k ∉ p :: i :: G :=
    fun hit => no ((List.mem_cons.mp ((List.mem_cons.mp hit).resolve_left
      (s.ep hk))).resolve_left (fun e => s.outside hi (e ▸ hk)))
  apply Common.tail_budget s n (bounds.j_le_t n) nd (n.len s)
  · exact outside a n.ha (fun e => ((mem_rest s.nd).mp e).2.1 rfl)
  · exact outside b n.hb (fun e => ((mem_rest s.nd).mp e).2.2.1 rfl)
  · exact outside h n.hh (fun e => ((mem_rest s.nd).mp e).2.2.2 rfl)
  · intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact n.room
    rcases List.mem_cons.mp hk with rfl | hk
    · exact extra
    exact Nat.le_trans n.room (s.high k ((mem_rest s.nd).mp hk).1)

#print axioms small_tail

end Transfers.Batch
