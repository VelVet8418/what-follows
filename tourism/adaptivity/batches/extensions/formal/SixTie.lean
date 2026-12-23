import TwoRoots
import TwoBatch

/-!
# Equal capacities outside the root rule out a two-question loss on six columns
-/

namespace Transfers.TwoRoots
open Batch

variable {m R v : Nat} {c x y : Row m} {a b i r : Fin m}
variable {f : Row m → Bool} {p : Nat → Fin m}

def flip (a b k : Fin m) := if k = a then b else if k = b then a else k

private theorem undo (a b k : Fin m) : flip a b (flip a b k) = k := by
  by_cases ka : k = a
  · simp [ka,flip]
  by_cases kb : k = b
  · subst k; simp [flip,ka]
  simp [flip,ka,kb]

private theorem map_nd {L : List (Fin m)} {σ : Fin m → Fin m} (nd : L.Nodup)
    (inj : Function.Injective σ) : (L.map σ).Nodup := by
  induction L with
  | nil => simp
  | cons k L ih =>
    rw [List.nodup_cons] at nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih nd.2⟩
    intro hk
    obtain ⟨w,hw,eq⟩ := List.mem_map.mp hk
    exact nd.1 (inj eq ▸ hw)

private theorem perm (a b : Fin m) : ((List.finRange m).map (flip a b)).Perm (List.finRange m) := by
  have inj : Function.Injective (flip a b) := fun x y e =>
    (undo a b x).symm.trans ((congrArg (flip a b) e).trans (undo a b y))
  apply (List.perm_ext_iff_of_nodup (map_nd (List.nodup_finRange m) inj) (List.nodup_finRange m)).mpr
  intro t
  exact ⟨fun _ => List.mem_finRange _, fun _ =>
    List.mem_map.mpr ⟨flip a b t,List.mem_finRange _,undo a b t⟩⟩

private theorem feasible_flip (tie : c a = c b) (hx : Feasible c R x) :
    Feasible c R (x ∘ flip a b) := by
  refine ⟨?_,?_⟩
  · intro k
    change x (flip a b k) ≤ c k
    have val : c (flip a b k) = c k := by
      unfold flip
      split
      · rename_i e; rw [e,tie]
      · split
        · rename_i e; rw [e,tie]
        · rfl
    exact Nat.le_trans (hx.1 _) (Nat.le_of_eq val)
  · unfold total
    rw [← List.map_map,((perm a b).map x).sum_nat]
    exact hx.2

def Invariant (f : Row m → Bool) (a b : Fin m) := ∀ x, f (x ∘ flip a b) = f x

private theorem above_flip {h : Nat} {u : Int} (a b : Fin m) (hx : AboveN x h u) :
    AboveN (x ∘ flip a b) h u := by
  obtain ⟨L,nd,len,ok⟩ := hx
  have inj : Function.Injective (flip a b) := fun x y e =>
    (undo a b x).symm.trans ((congrArg (flip a b) e).trans (undo a b y))
  refine ⟨L.map (flip a b),map_nd nd inj,by simp [len],?_⟩
  rw [List.map_map]
  have eq : (x ∘ flip a b) ∘ flip a b = x := by funext k; simp [Function.comp,undo]
  rwa [eq]

theorem peak_invariant (tie : c a = c b) (h k : Nat) (u z : Int) :
    Invariant (voteN c h k u z) a b := by
  have carry (x : Row m) (pass : voteN c h k u z x = true) :
      voteN c h k u z (x ∘ flip a b) = true := by
    obtain ⟨left,right⟩ := voteN_true.mp pass
    have eq : other c (x ∘ flip a b) = (other c x) ∘ flip a b := by
      funext s
      have val : c (flip a b s) = c s := by
        unfold flip
        split
        · rename_i e; rw [e,tie]
        · split
          · rename_i e; rw [e,tie]
          · rfl
      simp [Function.comp,other,val]
    exact voteN_true.mpr ⟨above_flip a b left,by rw [eq]; exact above_flip a b right⟩
  intro x
  apply Bool.eq_iff_iff.mpr
  refine ⟨fun h => ?_,carry x⟩
  have eq : (x ∘ flip a b) ∘ flip a b = x := by funext k; simp [Function.comp,undo]
  simpa only [eq] using carry _ h

private theorem swapped (tie : c a = c b) (sym : Invariant f a b) (ip : Reads c R f i p) :
    Reads c R f (flip a b i) (flip a b ∘ p) := by
  intro x y hx hy hi hp
  rw [← sym x,← sym y]
  exact ip _ _ (feasible_flip tie hx) (feasible_flip tie hy) hi hp

private theorem fixed_on_tie (size : m = 6) (many : Five c) (zero : c r = 0)
    (ar : a ≠ r) (br : b ≠ r) (ab : a ≠ b) (tie : c a = c b)
    (sym : Invariant f a b) (ip : Reads c R f i p) :
    ∃ L, List.length L ≤ 3 ∧ Sufficient c R f L := by
  have iq := swapped tie sym ip
  by_cases moved : i ≠ flip a b i
  · obtain ⟨k,fixed⟩ := fixed_three many moved ip iq
    exact ⟨_,Nat.le_refl _,fixed⟩
  have eq := Classical.byContradiction moved
  rw [← eq] at iq
  have off (k : Fin m) (fix : k = flip a b k) : k ≠ a ∧ k ≠ b := by
    constructor
    · intro e
      subst k
      simp [flip,ab] at fix
    · intro e
      subst k
      simp [flip,ab.symm] at fix
  let L := rest (List.finRange m) r a b
  have len := (rest_perm (List.nodup_finRange m) (List.mem_finRange r)
      (List.mem_finRange a) (List.mem_finRange b) ar.symm br.symm ab).length_eq
  simp only [List.length_cons,List.length_finRange] at len
  refine ⟨L,by unfold L; omega,?_⟩
  intro x y hx hy same
  have agree (k : Fin m) (fix : k = flip a b k) : x k = y k := by
    by_cases kr : k = r
    · subst k
      have := hx.1 r
      have := hy.1 r
      omega
    exact same k ((mem_rest (List.nodup_finRange m)).mpr ⟨List.mem_finRange _,kr,off k fix⟩)
  have xi := agree i eq
  apply Classical.byContradiction
  intro flipval
  have last := last_unique many ip iq hx hy xi flipval
  exact flipval (ip x y hx hy xi (agree _ last))

private def put (x : Row m) (r : Fin m) (v : Nat) : Row m :=
  fun l => if l = r then v else x l

private theorem put_other (x : Row m) (r : Fin m) (v : Nat) :
    (((List.finRange m).erase r).map (put x r v)).sum =
      (((List.finRange m).erase r).map x).sum := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro l hl
  have lr : l ≠ r := ((List.nodup_finRange m).mem_erase_iff.mp hl).1
  simp [put,lr]

private theorem put_total (x : Row m) (r : Fin m) (v : Nat) :
    total (put x r v) + x r = total x + v := by
  unfold total
  rw [list_mass (put x r v) (List.mem_finRange r),list_mass x (List.mem_finRange r),put_other]
  have : put x r v r = v := by simp [put]
  omega

private theorem remove (hx : Feasible c R x) :
    Feasible (put c r 0) (R-x r) (put x r 0) := by
  refine ⟨?_,?_⟩
  · intro l
    unfold put
    split
    · exact Nat.le_refl _
    · exact hx.1 _
  have := put_total x r 0
  have := hx.2
  omega

private theorem insert (hx : Feasible (put c r 0) (R-v) x) (cap : v ≤ c r) (size : v ≤ R) :
    Feasible c R (put x r v) := by
  refine ⟨?_,?_⟩
  · intro l
    have := hx.1 l
    by_cases lr : l = r
    · subst l
      simpa [put] using cap
    simpa [put,lr] using this
  have := put_total x r v
  have := hx.2
  have h := hx.1 r
  simp [put] at h
  omega

private theorem lift_sym (ar : a ≠ r) (br : b ≠ r) (sym : Invariant f a b) :
    Invariant (fun x => f (put x r v)) a b := by
  intro x
  have eq : put (x ∘ flip a b) r v = (put x r v) ∘ flip a b := by
    funext k
    by_cases kr : k = r
    · subst k
      simp [put,Function.comp,flip,ar.symm,br.symm]
    by_cases ka : k = a
    · subst k
      simp [put,Function.comp,flip,ar,br]
    by_cases kb : k = b
    · subst k
      simp [put,Function.comp,flip,ar,br,ka]
    simp [put,Function.comp,flip,ka,kb,kr]
  change f (put (x ∘ flip a b) r v) = f (put x r v)
  rw [eq,sym _]

private def first (r : Fin m) : Tree m → Fin m
  | .leaf _ => r
  | .ask i _ => i

private theorem one (t : Tree m) (len : (t.path x).length ≤ 1)
    (eq : x (first r t) = y (first r t)) : t.eval x = t.eval y := by
  cases t with
  | leaf _ => rfl
  | ask j next =>
    change x j = y j at eq
    rw [Tree.eval,Tree.eval,← eq]
    rw [Tree.path,List.length_cons] at len
    cases hn : next (x j) with
    | leaf _ => rfl
    | ask _ _ =>
      rw [hn,Tree.path,List.length_cons] at len
      omega

private theorem extract {next : Nat → Tree m}
    (sol : (Tree.ask r next).Solves c R f) (bound : (Tree.ask r next).Within c R 3)
    (cap : v ≤ c r) (size : v ≤ R) :
    ∃ i p, Reads (put c r 0) (R-v) (fun x => f (put x r v)) i p := by
  have run (x : Row m) (hx : Feasible (put c r 0) (R-v) x) :
      (next v).eval (put x r v) = f (put x r v) ∧ ((next v).path (put x r v)).length ≤ 2 := by
    have ok := insert hx cap size
    have go := sol _ ok
    have len := bound _ ok
    have eq : put x r v r = v := by simp [put]
    rw [Tree.eval,eq] at go
    rw [Tree.path,List.length_cons,eq] at len
    exact ⟨go,by omega⟩
  cases nt : next v with
  | leaf _ =>
    refine ⟨r,fun _ => r,?_⟩
    intro x y hx hy _ _
    change f (put x r v) = f (put y r v)
    rw [← (run x hx).1,← (run y hy).1,nt,Tree.eval,Tree.eval]
  | ask i more =>
    let p (w : Nat) := first r (more (if i = r then v else w))
    refine ⟨i,p,?_⟩
    intro x y hx hy eq pair
    change f (put x r v) = f (put y r v)
    have xi : put x r v i = put y r v i := by simp [put,eq]
    have len := (run x hx).2
    rw [nt,Tree.path,List.length_cons] at len
    rw [← (run x hx).1,← (run y hy).1,nt,Tree.eval,Tree.eval,← xi]
    apply one (r := r) _ (by omega)
    change put x r v (p (x i)) = put y r v (p (x i))
    unfold put
    rw [pair]

/-- The first list contains just the root. On each reply a fixed list
of size at most three follows. The root and depth refer to the given tree. -/
theorem two_lists (size : m = 6) (pos : ∀ k, 0 < c k) (ar : a ≠ r) (br : b ≠ r)
    (ab : a ≠ b) (tie : c a = c b) (sym : Invariant f a b)
    {next : Nat → Tree m}
    (sol : (Tree.ask r next).Solves c R f) (bound : (Tree.ask r next).Within c R 3) :
    TwoBatchAtMost c R f 4 := by
  apply two_batch_iff.mpr
  refine ⟨[r],?_⟩
  intro x hx
  have many : Five (put c r 0) := by
    refine ⟨(List.finRange m).erase r,(List.nodup_finRange m).erase r,?_,?_⟩
    · rw [List.length_erase_of_mem (List.mem_finRange r),List.length_finRange,size]
      omega
    intro l hl
    have ne := ((List.nodup_finRange m).mem_erase_iff.mp hl).1
    simpa [put,ne] using pos l
  have small : x r ≤ R := by
    have := cell_le_mass x (List.mem_finRange r)
    rw [← hx.2]
    exact this
  obtain ⟨i,p,ip⟩ := extract sol bound (hx.1 r) small
  obtain ⟨L,len,ok⟩ := fixed_on_tie size many (r := r) (by simp [put]) ar br ab
    (by simpa [put,ar,br] using tie) (lift_sym ar br sym) ip
  refine ⟨L,by simp; omega,?_⟩
  intro y z hy hz ay az same
  have yr := ay r (by simp)
  have zr := az r (by simp)
  have ry : Feasible (put c r 0) (R-x r) (put y r 0) := by rw [← yr]; exact remove hy
  have rz : Feasible (put c r 0) (R-x r) (put z r 0) := by rw [← zr]; exact remove hz
  have eq := ok _ _ ry rz (fun k hk => by simp [put,same k hk])
  have eqy : put (put y r 0) r (x r) = y := by
    funext k; by_cases kr : k = r <;> simp [put,kr,yr]
  have eqz : put (put z r 0) r (x r) = z := by
    funext k; by_cases kr : k = r <;> simp [put,kr,zr]
  simpa only [eqy,eqz] using eq

/-- In a six-column two-peak problem a depth-three tree with a repeated
capacity outside its root can always be converted into two batches of cost four. -/
theorem six_columns {h k : Nat} {u z : Int}
    (size : m = 6) (pos : ∀ l, 0 < c l) (ar : a ≠ r) (br : b ≠ r)
    (ab : a ≠ b) (tie : c a = c b) {next : Nat → Tree m}
    (sol : (Tree.ask r next).Solves c R (voteN c h k u z))
    (bound : (Tree.ask r next).Within c R 3) :
    TwoBatchAtMost c R (voteN c h k u z) 4 :=
  two_lists size pos ar br ab tie (peak_invariant tie h k u z) sol bound

#print axioms peak_invariant
#print axioms two_lists
#print axioms six_columns

end Transfers.TwoRoots
