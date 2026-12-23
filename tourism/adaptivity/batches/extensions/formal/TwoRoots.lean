import BatchBuild

/-!
# Two different first queries at depth two give a fixed list of size three.

Any Boolean decision on a bounded integer slice. The five positive
capacities can be accompanied by any number of zero capacities.
-/
namespace Transfers.TwoRoots
open Batch

variable {m R v w u : Nat} {c x y : Row m} {i j a b : Fin m}
variable {f : Row m → Bool} {p q : Nat → Fin m}

/-- After the first reply at i, the value at p of that reply determines the label.
A constant branch may read any position, including i. -/
def Reads (c : Row m) (R : Nat) (f : Row m → Bool) (i : Fin m)
    (p : Nat → Fin m) : Prop :=
  ∀ x y, Feasible c R x → Feasible c R y → x i = y i → x (p (x i)) = y (p (x i)) → f x = f y

def Five (c : Row m) : Prop :=
  ∃ L : List (Fin m), L.Nodup ∧ 5 ≤ L.length ∧ ∀ z ∈ L, 0 < c z

theorem Five.spare (many : Five c) (i j a b : Fin m) :
    ∃ l, l ≠ i ∧ l ≠ j ∧ l ≠ a ∧ l ≠ b ∧ 0 < c l := by
  obtain ⟨L,nd,len,pos⟩ := many
  apply Classical.byContradiction
  intro none
  have sub : L ⊆ [i,j,a,b] := by
    intro l hl
    by_cases hi : l = i
    · simp [hi]
    by_cases hj : l = j
    · simp [hj]
    by_cases ha : l = a
    · simp [ha]
    by_cases hb : l = b
    · simp [hb]
    exact False.elim (none ⟨l,hi,hj,ha,hb,pos l hl⟩)
  have := nd.length_le_of_subset sub
  simp only [List.length_cons,List.length_nil] at this
  omega

def Jump (c : Row m) (R : Nat) (f : Row m → Bool) (i a : Fin m) (v u : Nat) : Prop :=
  ∃ x y, Feasible c R x ∧ Feasible c R y ∧ x i = v ∧ y i = v ∧
    x a = u+1 ∧ y a = u ∧ f x ≠ f y

private theorem adjacent (ip : Reads c R f i p) (hx : Feasible c R x) (hy : Feasible c R y)
    (same : x i = y i) (diff : f x ≠ f y) :
    ∃ u, Jump c R f i (p (x i)) (x i) u := by
  obtain ⟨s,t,_,_,r,z,hr,hz,ar,az,mv,flip⟩ :=
    local_flip (q := [i]) hx hy (by simpa [Agree]) diff
  have ri : r i = x i := (ar i (by simp)).trans same.symm
  have zi : z i = x i := (az i (by simp)).trans same.symm
  by_cases hs : p (x i) = s
  · exact ⟨z s,r,z,hr,hz,ri,zi,by rw [hs,mv.loss],by rw [hs],flip⟩
  by_cases ht : p (x i) = t
  · exact ⟨r t,z,r,hz,hr,zi,ri,by rw [ht,mv.gain],by rw [ht],flip.symm⟩
  exact False.elim (flip (ip r z hr hz (ri.trans zi.symm) (by rw [ri]; exact mv.off _ hs ht)))

private abbrev rem (i j a : Fin m) := rest (List.finRange m) i j a

private theorem decomp (ij : i ≠ j) (ia : i ≠ a) (ja : j ≠ a) (x : Row m) :
    total x = x i + (x j + (x a + ((rem i j a).map x).sum)) := by
  have pm := rest_perm (List.nodup_finRange m) (List.mem_finRange i)
    (List.mem_finRange j) (List.mem_finRange a) ij ia ja
  simpa only [total,rem,List.map_cons,List.sum_cons] using (pm.map x).sum_nat.symm

private theorem inside (l : Fin m) :
    l ∈ rem i j a ↔ l ≠ i ∧ l ≠ j ∧ l ≠ a := by
  simp [rem,mem_rest (List.nodup_finRange m)]

private theorem two (many : Five c) (i j a : Fin m) :
    2 ≤ ((rem i j a).map c).sum := by
  obtain ⟨l,li,lj,la,_,pl⟩ := many.spare i j a a
  obtain ⟨k,ki,kj,ka,kl,pk⟩ := many.spare i j a l
  have ml : l ∈ rem i j a := (inside l).mpr ⟨li,lj,la⟩
  have mk : k ∈ (rem i j a).erase l :=
    (List.mem_erase_of_ne kl).mpr ((inside k).mpr ⟨ki,kj,ka⟩)
  rw [list_mass c ml]
  have := cell_le_mass c mk
  omega

private theorem bounds (jp : Jump c R f i a v u) (ij : i ≠ j) (ia : i ≠ a) (ja : j ≠ a) :
    v ≤ c i ∧ u < c a ∧ v + u + 1 ≤ R ∧ R + c i + c a ≤ v + u + total c := by
  obtain ⟨r,z,hr,hz,ri,zi,ra,za,_⟩ := jp
  have br := hr.1 i
  have ba := hr.1 a
  have bz := hz.1 j
  have cap := mass_sum_le (U := rem i j a) (x := z) (y := c) (fun k _ => hz.1 k)
  have tr := hr.2
  have tz := hz.2
  rw [decomp ij ia ja] at tr tz ⊢
  omega



private theorem realize (many : Five c) (ij : i ≠ j) (ia : i ≠ a) (ja : j ≠ a)
    (hv : v ≤ c i) (hw : w ≤ c j) (hu : u < c a)
    (lo : v+w+u+1 ≤ R) (hi : R+c i+c j+c a ≤ v+w+u+total c) (b : Fin m) :
    ∃ r z, Feasible c R r ∧ Feasible c R z ∧ r i = v ∧ z i = v ∧ r j = w ∧ z j = w ∧
      r a = u+1 ∧ z a = u ∧ (b ≠ a → r b = z b) := by
  obtain ⟨l,li,lj,la,lb,pl⟩ := many.spare i j a b
  have ml : l ∈ rem i j a := (inside l).mpr ⟨li,lj,la⟩
  let L := (rem i j a).erase l
  let t := min (R-(v+w+u+1)) (c l - 1)
  let n := R-(v+w+u+1)-t
  rw [decomp ij ia ja c,list_mass c ml] at hi
  have fit : n ≤ (L.map c).sum := by unfold L n t; omega
  obtain ⟨g,sum,cap,_⟩ := allocate_zeros ((rest_nd (List.nodup_finRange m) i j a).erase l) c n fit
  let put : Nat → Nat → Row m := fun A B k =>
    if k = i then v else if k = j then w else if k = a then A else if k = l then B else g k
  have pj (A B) : put A B j = w := by simp [put,ij.symm]
  have pa (A B) : put A B a = A := by simp [put,ia.symm,ja.symm]
  have ok (A B : Nat) (fa : A ≤ c a) (fl : B ≤ c l) (mass : A+B = u+1+t) :
      Feasible c R (put A B) := by
    refine ⟨?_,?_⟩
    · intro k
      unfold put
      split
      · subst k; exact hv
      split
      · subst k; exact hw
      split
      · subst k; exact fa
      split
      · subst k; exact fl
      · rename_i ki kj ka kl
        exact cap k ((List.mem_erase_of_ne kl).mpr ((inside k).mpr ⟨ki,kj,ka⟩))
    · have mi : put A B i = v := by simp [put]
      have lm : put A B l = B := by simp [put,li,lj,la]
      have same (k) (hk : k ∈ L) : put A B k = g k := by
        obtain ⟨ki,kj,ka⟩ := (inside k).mp (List.mem_of_mem_erase hk)
        have kl : k ≠ l := by
          intro e
          subst k
          exact (rest_nd (List.nodup_finRange m) i j a).not_mem_erase hk
        simp [put,ki,kj,ka,kl]
      rw [decomp ij ia ja,mi,pj,pa,list_mass _ ml,lm,List.map_congr_left same,sum]
      unfold n t at *
      omega
  refine ⟨put (u+1) t,put u (t+1),ok _ _ hu (by unfold t; omega) rfl,
    ok _ _ (by omega) (by unfold t; omega) (by omega),by simp [put],by simp [put],
    pj _ _,pj _ _,pa _ _,pa _ _,?_⟩
  intro ba
  simp [put,ba,lb.symm]

private theorem cross (many : Five c) (ij : i ≠ j) (ia : i ≠ a) (ja : j ≠ a)
    (ip : Reads c R f i p) (jq : Reads c R f j q)
    (pick : p v = a) (jp : Jump c R f i a v u)
    (hw : w ≤ c j) (lo : v+w+u+1 ≤ R) (hi : R+c i+c j+c a ≤ v+w+u+total c) :
    q w = a ∧ Jump c R f j a w u := by
  obtain ⟨hv,hu,_,_⟩ := bounds jp ij ia ja
  obtain ⟨r,z,hr,hz,ri,zi,rj,zj,ra,za,off⟩ := realize many ij ia ja hv hw hu lo hi (q w)
  obtain ⟨s,t,hs,ht,si,ti,sa,ta,diff⟩ := jp
  have flip : f r ≠ f z := by
    have left := ip s r hs hr (si.trans ri.symm) (by rw [si,pick,sa,ra])
    have right := ip t z ht hz (ti.trans zi.symm) (by rw [ti,pick,ta,za])
    rwa [← left,← right]
  refine ⟨?_,r,z,hr,hz,rj,zj,ra,za,flip⟩
  apply Classical.byContradiction
  intro ne
  exact flip (jq r z hr hz (rj.trans zj.symm) (by rw [rj]; exact off ne))


private theorem spread (many : Five c) (ij : i ≠ j) (ia : i ≠ a) (ja : j ≠ a)
    (ip : Reads c R f i p) (jq : Reads c R f j q)
    (pick : p v = a) (jp : Jump c R f i a v u)
    (z : Nat) (hz : z ≤ c i) (lo : z+u+1 ≤ R) (hi : R+c i+c a ≤ z+u+total c) :
    p z = a ∧ Jump c R f i a z u := by
  obtain ⟨hv,_,lv,bv⟩ := bounds jp ij ia ja
  suffices aux : ∀ n z : Nat, z ≤ c i → z+u+1 ≤ R → R+c i+c a ≤ z+u+total c →
      v ≤ z+n → z ≤ v+n → p z = a ∧ Jump c R f i a z u from
    aux (v+z) z hz lo hi (by omega) (by omega)
  intro n
  induction n with
  | zero =>
    intro r _ _ _ h1 h2
    have : r = v := by omega
    subst r
    exact ⟨pick,jp⟩
  | succ n ih =>
    intro r hr lr br h1 h2
    let t := if r < v then r+1 else if v < r then r-1 else r
    have dist : t ≤ r+1 ∧ r ≤ t+1 ∧ v ≤ t+n ∧ t ≤ v+n ∧
        t ≤ c i ∧ t+u+1 ≤ R ∧ R+c i+c a ≤ t+u+total c := by
      unfold t; split
      · omega
      · split <;> omega
    obtain ⟨pt,jt⟩ := ih t dist.2.2.2.2.1 dist.2.2.2.2.2.1 dist.2.2.2.2.2.2
      dist.2.2.1 dist.2.2.2.1
    let s := min (c j) (R-(max t r + u+1))
    have big : c i+c j+c a+2 ≤ total c := by
      rw [decomp ij ia ja]
      have := two many i j a
      omega
    have edge : s ≤ c j ∧ t+s+u+1 ≤ R ∧ R+c i+c j+c a ≤ t+s+u+total c ∧
        s+r+u+1 ≤ R ∧ R+c j+c i+c a ≤ s+r+u+total c := by unfold s; omega
    obtain ⟨qs,js⟩ := cross many ij ia ja ip jq pt jt edge.1 edge.2.1 edge.2.2.1
    exact cross many ij.symm ja ia jq ip qs js hr edge.2.2.2.1 edge.2.2.2.2

private theorem unique (many : Five c) (ij : i ≠ j)
    (ip : Reads c R f i p) (jq : Reads c R f j q)
    (ia : i ≠ a) (ja : j ≠ a) (pa : p v = a) (jp : Jump c R f i a v u)
    {t : Nat} (ib : i ≠ b) (jb : j ≠ b) (pb : p w = b) (kp : Jump c R f i b w t) : a = b := by
  apply Classical.byContradiction
  intro ab
  obtain ⟨hv,hu,lv,bv⟩ := bounds jp ij ia ja
  obtain ⟨hw,ht,lw,bw⟩ := bounds kp ij ib jb
  have sum : c i+c a+c b ≤ total c := by
    rw [decomp ia ib ab]; omega
  let r := min (c i) (R-(max t u+1))
  have ri : r ≤ c i ∧ r+u+1 ≤ R ∧ R+c i+c a ≤ r+u+total c ∧
      r+t+1 ≤ R ∧ R+c i+c b ≤ r+t+total c := by unfold r; omega
  have first := (spread many ij ia ja ip jq pa jp r ri.1 ri.2.1 ri.2.2.1).1
  have second := (spread many ij ib jb ip jq pb kp r ri.1 ri.2.2.2.1 ri.2.2.2.2).1
  exact ab (first.symm.trans second)

/-- A fixed set consisting of the two possible roots and at most one
additional position solves every instance admitting these two trees. -/
theorem fixed_three (many : Five c) (ij : i ≠ j)
    (ip : Reads c R f i p) (jq : Reads c R f j q) :
    ∃ a, Sufficient c R f [i,j,a] := by
  by_cases used : ∃ v u : Nat, i ≠ p v ∧ j ≠ p v ∧ Jump c R f i (p v) v u
  · obtain ⟨v,u,ia,ja,jp⟩ := used
    refine ⟨p v,?_⟩
    intro x y hx hy same
    have xi := same i (by simp)
    apply Classical.byContradiction
    intro flip
    obtain ⟨t,kt⟩ := adjacent ip hx hy xi flip
    apply flip
    apply ip x y hx hy xi
    apply same
    by_cases ib : i = p (x i)
    · simp [← ib]
    by_cases jb : j = p (x i)
    · simp [← jb]
    have eq := unique many ij ip jq ia ja rfl jp ib jb rfl kt
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by simp [eq]))
  · refine ⟨i,?_⟩
    intro x y hx hy same
    have xi := same i (by simp)
    apply Classical.byContradiction
    intro flip
    obtain ⟨t,kt⟩ := adjacent ip hx hy xi flip
    apply used
    refine ⟨x i,t,?_,?_,kt⟩
    · intro ib
      exact flip (ip x y hx hy xi (by rw [← ib]; exact xi))
    · intro jb
      exact flip (ip x y hx hy xi (by rw [← jb]; exact same j (by simp)))

/-- On any nonconstant branch the last query is unique. -/
theorem last_unique (many : Five c) (ip : Reads c R f i p) (iq : Reads c R f i q)
    (hx : Feasible c R x) (hy : Feasible c R y) (same : x i = y i) (diff : f x ≠ f y) :
    p (x i) = q (x i) := by
  apply Classical.byContradiction
  intro ne
  let a := p (x i)
  let j := q (x i)
  have ia : i ≠ a := by
    intro e
    exact diff (ip x y hx hy same (by change x a = y a; rw [← e]; exact same))
  have ij : i ≠ j := by
    intro e
    exact diff (iq x y hx hy same (by change x j = y j; rw [← e]; exact same))
  have ja : j ≠ a := Ne.symm ne
  obtain ⟨u,jp⟩ := adjacent ip hx hy same diff
  obtain ⟨hv,hu,lo,hi⟩ := bounds jp ij ia ja
  let w := min (c j) (R-(x i+u+1))
  have big : c i+c j+c a+2 ≤ total c := by rw [decomp ij ia ja]; have := two many i j a; omega
  have ok : w ≤ c j ∧ x i+w+u+1 ≤ R ∧ R+c i+c j+c a ≤ x i+w+u+total c := by
    unfold w; unfold a at big ⊢; omega
  obtain ⟨r,z,hr,hz,ri,zi,rj,zj,ra,za,_⟩ := realize many ij ia ja hv ok.1 hu ok.2.1 ok.2.2 a
  obtain ⟨s,t,hs,ht,si,ti,sa,ta,flip⟩ := jp
  have left := ip s r hs hr (si.trans ri.symm) (by rw [si,sa,ra])
  have right := ip t z ht hz (ti.trans zi.symm) (by rw [ti,ta,za])
  have mid := iq r z hr hz (ri.trans zi.symm) (by rw [ri]; exact rj.trans zj.symm)
  exact flip (left.trans (mid.trans right.symm))

#print axioms last_unique
#print axioms fixed_three

end Transfers.TwoRoots
