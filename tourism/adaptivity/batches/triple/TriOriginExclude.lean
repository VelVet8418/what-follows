import TriOriginReduce

/-!
# A second-row witness cannot meet a fixed companion

Build a new crossing with the proposed witness on the original table.
The shared entries are all positive in the second row, so normalization
retains the proposed list itself.
-/

namespace Transfers.Triple.Origin

variable {m R d t q k : Nat} {c z x y w r α : Row m} {u v : Int}
  {E L A B C D W M Y U V G F Q P X : List (Fin m)} {p i j a b g h : Fin m} {S : List Nat}

variable (o : Origin c R d u v E p L z j A C D B W α t)
include o

private theorem free (nd : Y.Nodup) (len : Y.length = 3) (ac : a ∈ C) (ay : a ∈ Y) :
    ∃ h F, (h :: F).Nodup ∧ F.length = D.length ∧
      ∀ i ∈ h :: F, i ∈ E ∧ i ∉ C ∧ i ∉ Y := by
  obtain ⟨U, nu, mem, cnt, _⟩ := avoid_columns o.setup.nd (C ++ Y.erase a)
  rw [List.length_append, List.length_erase_of_mem ay, len] at cnt
  have := o.length
  have := o.setup.five
  have enough : D.length + 1 ≤ U.length := by omega
  let V := U.take (D.length + 1)
  have size : V.length = D.length + 1 := by rw [List.length_take, Nat.min_eq_left enough]
  have clean : V.Nodup := (List.take_sublist ..).nodup nu
  have reach : V ⊆ U := (List.take_sublist ..).subset
  obtain ⟨h,F,eq⟩ := List.exists_cons_of_ne_nil
    (show V ≠ [] by intro e; rw [e, List.length_nil] at size; omega)
  rw [eq, List.length_cons] at size
  rw [eq] at clean reach
  refine ⟨h,F,clean,by omega,?_⟩
  intro i hi
  obtain ⟨ie, miss⟩ := (mem i).mp (reach hi)
  rw [List.mem_append, not_or] at miss
  exact ⟨ie, miss.1, fun iy => miss.2 (nd.mem_erase_iff.mpr
    ⟨fun eq => miss.1 (eq.symm ▸ ac),iy⟩)⟩

private theorem contradiction (nd : Y.Nodup) (len : Y.length = 3)
    (yes : v < (↑(Y.map (best c z C)).sum : Int)) (ac : a ∈ C) (ay : a ∈ Y)
    (good : ∀ k ∈ Y, k ∈ W ∨ k ∈ C ∧ 0 < other c z k) : False := by
  obtain ⟨h,F,clean,size,free⟩ := o.free nd len ac ay
  have hh := free h List.mem_cons_self
  have ffree (k) (hk : k ∈ F) := free k (List.mem_cons_of_mem h hk)
  have bl : (C ++ F).length = 2 := by rw [List.length_append, size, o.length]
  have be : C ++ F ⊆ E := fun {_} hk => (List.mem_append.mp hk).elim
    (fun hit => o.ce hit) (fun hit => (ffree _ hit).1)
  have bf := append_nd o.cd (List.nodup_cons.mp clean).2
    (fun i hi hit => (ffree i hit).2.1 hi)
  have hb : h ∉ C ++ F := fun hit =>
    (List.mem_append.mp hit).elim hh.2.1 (List.nodup_cons.mp clean).1
  have jp := o.setup.lp o.donor
  have pj := jp.symm
  have hj : h ≠ j := fun eq => o.setup.outside o.donor (eq ▸ hh.1)
  have hp := o.setup.ep hh.1
  have pb : p ∉ C ++ F := fun hit => o.setup.mp (be hit)
  have jb : j ∉ C ++ F := fun hit => o.setup.outside o.donor (be hit)
  let x : Row m := fun k => if k = p then z p else if k = j then 1 else
    if k = h then J R u else if k ∈ C then z k else if k ∈ F then t else 0
  have xp : x p = z p := by simp [x]
  have xj : x j = 1 := by simp [x,jp]
  have xh : x h = J R u := by simp [x,hp,hj]
  have xc (k) (hk : k ∈ C) : x k = z k := by
    have kh : k ≠ h := fun eq => hh.2.1 (eq ▸ hk)
    have kj : k ≠ j := fun eq => o.cl hk (eq.symm ▸ o.donor)
    simp [x,o.setup.ep (o.ce hk),kj,kh,hk]
  have xf (k) (hk : k ∈ F) : x k = t := by
    obtain ⟨ke, kc, _⟩ := ffree k hk
    have kj : k ≠ j := fun eq => o.setup.outside o.donor (eq ▸ ke)
    have kh : k ≠ h := fun eq => (List.nodup_cons.mp clean).1 (eq ▸ hk)
    simp [x,o.setup.ep ke,kj,kh,kc,hk]
  have empty (k) (kp : k ≠ p) (kj : k ≠ j) (kh : k ≠ h) (out : k ∉ C ++ F) : x k = 0 := by
    rw [List.mem_append, not_or] at out
    simp [x,kp,kj,kh,out.1,out.2]
  have vals : ((C ++ F).map x).Perm (A.map z) := by
    apply List.Perm.trans _ (o.split.map z)
    have flat (k) (hk : k ∈ D) := o.zd hk
    rw [List.map_append, List.map_append, List.map_congr_left xc,
      List.map_congr_left (g := fun _ => t) xf, List.map_congr_left (g := fun _ => t) flat,
      List.map_const', List.map_const', size]
  have low := o.jump.low
  have pos := o.norm.pos
  have hx : Feasible c R x := by
    constructor
    · intro k
      by_cases kp : k = p
      · rw [kp,xp]; exact o.hz.1 p
      by_cases kj : k = j
      · rw [kj,xj]; exact o.setup.pos j
      by_cases kh : k = h
      · rw [kh,xh]
        have := o.high hh.1
        have := o.jt
        omega
      by_cases kc : k ∈ C
      · rw [xc k kc]; exact o.hz.1 k
      by_cases kf : k ∈ F
      · rw [xf k kf]
        have := o.high (ffree k kf).1
        omega
      rw [empty k kp kj kh (by simp [kc,kf])]
      exact Nat.zero_le _
    · have nd' : (p :: j :: h :: (C ++ F)).Nodup :=
        List.nodup_cons.mpr ⟨fun hit => (List.mem_cons.mp hit).elim pj
          (fun e => (List.mem_cons.mp e).elim hp.symm pb),
          List.nodup_cons.mpr ⟨fun e => (List.mem_cons.mp e).elim hj.symm jb,
            List.nodup_cons.mpr ⟨hb,bf⟩⟩⟩
      have off (k) (hk : k ∉ p :: j :: h :: (C ++ F)) : x k = 0 := by
        simp only [List.mem_cons, not_or] at hk
        exact empty k hk.1 hk.2.1 hk.2.2.1 hk.2.2.2
      rw [Batch.total_supported nd' off]
      simp only [List.map_cons, List.sum_cons, xp, xj, xh, vals.sum_nat]
      have := o.jump.cap
      have := o.norm.j_eq o.setup
      have := o.norm.cap
      omega
  have cross : Cross c x 3 u p j (C ++ F) t := by
    refine ⟨bf,by rw [bl],pb,jb,by omega,by rw [xp]; exact o.jump.room,
      by rw [xp, vals.sum_nat]; exact o.jump.cap,?_,by omega,?_,?_⟩
    · rw [List.map_cons,xp]
      exact (vals.cons _).mem_iff.mpr o.jump.att
    · intro k hk
      obtain ⟨i, hi, eq⟩ := List.mem_map.mp (vals.mem_iff.mp (List.mem_map_of_mem hk))
      exact eq ▸ o.jump.high i hi
    · intro k kp out
      by_cases kj : k = j
      · rw [kj,xj]; exact pos
      by_cases kh : k = h
      · rw [kh,xh]; exact o.jt
      rw [empty k kp kj kh out]
      exact Nat.zero_le _
  have ye : Y ⊆ E := fun {_} hk => (good _ hk).elim
    (fun h => o.norm.we h) (fun h => o.ce h.1)
  have same (k) (hk : k ∈ Y) : other c x k = best c z C k := by
    by_cases kc : k ∈ C
    · simp [best, kc, other, xc k kc]
    have kj : k ≠ j := fun e => o.setup.outside o.donor (e ▸ ye hk)
    have kh : k ≠ h := fun e => hh.2.2 (e ▸ hk)
    have miss : k ∉ C ++ F := fun hit => (List.mem_append.mp hit).elim kc
      (fun f => (ffree k f).2.2 hk)
    simp [best, kc, other, empty k (o.setup.ep (ye hk)) kj kh miss]
  have positive (k) (hk : k ∈ C ++ F) (ky : k ∈ Y) : 0 < other c x k := by
    have kc := (List.mem_append.mp hk).resolve_right (fun f => (ffree k f).2.2 ky)
    have := ((good k ky).resolve_left (o.cw k kc)).2
    rw [same k ky, best, ite_eq_left kc]
    exact this
  obtain ⟨y, hy, tr⟩ := Batch.move_unit hx jp cross.pos cross.room
  obtain ⟨_, _, norm⟩ := normalize_given o.setup (.inl ⟨rfl,o.donor⟩) hx hy tr cross nd len
    (fun hit => o.setup.mp (ye hit)) (by rw [List.map_congr_left same]; exact yes) positive
  exact o.cw a ac ((o.laws.common o.norm norm).mem_iff.mp ay)

theorem exclude (fixed : Agree C x z) (nd : Y.Nodup) (len : Y.length = 3)
    (yes : v < (↑(Y.map (other c x)).sum : Int)) : ∀ a ∈ Y, a ∉ C := by
  intro a ay ac
  obtain ⟨V,nv,lv,pass,⟨b,bc,bv⟩,good⟩ := o.reduce fixed nd len yes ac ay
  exact o.contradiction nv lv pass bc bv good

#print axioms exclude

end Transfers.Triple.Origin
