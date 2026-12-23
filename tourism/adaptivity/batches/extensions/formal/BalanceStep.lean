import BatchFrame

/-!
# Exchanging a large queried column for a smaller one

Given any set of inputs, inject it into the same bounded slice while
using no more reply classes. The extra map (the tag) associates each
new input to an original representative. Equal tagged replies imply
equal new replies. This works simultaneously for any number of classes.
-/
namespace Transfers.Balance
open scoped Classical
noncomputable section

variable {m R : Nat} {c x y : Row m} {P : Row m → Prop} {s : Row m → Row m}
  {i j : Fin m} {W : List (Fin m)}

theorem refl (Q : List (Fin m)) (x : Row m) : Agree Q x x := fun _ _ => rfl

theorem sym {Q : List (Fin m)} (h : Agree Q x y) : Agree Q y x :=
  fun k hk => (h k hk).symm

theorem trans {Q : List (Fin m)} {z : Row m} (h : Agree Q x y) (g : Agree Q y z) :
    Agree Q x z := fun k hk => (h k hk).trans (g k hk)

private def values (P : Row m → Prop) (s : Row m → Row m) (W : List (Fin m))
    (j : Fin m) (M : Nat) (x : Row m) : List Nat :=
  (List.range (M+1)).filter fun a =>
    decide (∃ w, P w ∧ Agree W (s x) (s w) ∧ s w j = a)

private theorem same_values {M : Nat} (h : Agree W (s x) (s y)) :
    values P s W j M x = values P s W j M y := by
  unfold values
  apply List.filter_congr
  intro a _
  have eq (w) : Agree W (s x) (s w) ↔ Agree W (s y) (s w) :=
    ⟨trans (sym h),trans h⟩
  simp only [eq]

private theorem contains (hx : P x) (ok : Feasible c R (s x)) :
    s x j ∈ values P s W j (c j) x :=
  List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le (ok.1 j)),
    decide_eq_true ⟨x,hx,refl _ _,rfl⟩⟩

private theorem ordered (P : Row m → Prop) (s : Row m → Row m) (W : List (Fin m))
    (j : Fin m) (M : Nat) (x : Row m) :
    (values P s W j M x).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

private theorem rank_lower {L : List Nat} (ord : L.Pairwise (· < ·)) (i : Nat)
    (hi : i < L.length) : i ≤ L[i] := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hn : n < L.length := by omega
    exact Nat.le_trans (Nat.succ_le_succ (ih hn))
      (List.pairwise_iff_getElem.mp ord n (n+1) hn hi (by omega))

private theorem rank_increases {L : List Nat} {a b : Nat} (ord : L.Pairwise (· < ·))
    (left : a ∈ L) (right : b ∈ L) (lt : a < b) : L.idxOf a < L.idxOf b := by
  have a0 := List.idxOf_lt_length_iff.mpr left
  have b0 := List.idxOf_lt_length_iff.mpr right
  have ha := List.getElem_idxOf a0
  have hb := List.getElem_idxOf b0
  by_cases h : L.idxOf b < L.idxOf a
  · have := List.pairwise_iff_getElem.mp ord _ _ b0 a0 h
    omega
  by_cases e : L.idxOf b = L.idxOf a
  · have : L[L.idxOf b] = L[L.idxOf a] := by simp [e]
    omega
  omega

/-- Select distinct smaller answers, preserving enough room on the larger column. -/
private def compress (L : List Nat) (n M a : Nat) := max (L.idxOf a) (a-(M-n))

private theorem compressed {L : List Nat} {n M a : Nat} (ord : L.Pairwise (· < ·))
    (mem : a ∈ L) (few : L.length ≤ n+1) (le : n ≤ M) (bound : a ≤ M) :
    compress L n M a ≤ n ∧ compress L n M a ≤ a ∧ a+n ≤ compress L n M a+M := by
  have idx := List.idxOf_lt_length_iff.mpr mem
  have small := rank_lower ord _ idx
  rw [List.getElem_idxOf idx] at small
  unfold compress
  omega

private theorem compress_inj {L : List Nat} {n M a b : Nat} (ord : L.Pairwise (· < ·))
    (left : a ∈ L) (right : b ∈ L) (eq : compress L n M a = compress L n M b) :
    a = b := by
  unfold compress at eq
  have up := rank_increases ord left right
  have down := rank_increases ord right left
  omega

private def replace (i j : Fin m) (x : Row m) (b : Nat) : Row m :=
  fun k => if k = i then b else if k = j then x i+x j-b else x k

private theorem replace_ok {b : Nat} (ok : Feasible c R x) (ne : i ≠ j)
    (limits : b ≤ c i ∧ b ≤ x j ∧ x j+c i ≤ b+c j) :
    Feasible c R (replace i j x b) := by
  constructor
  · intro k
    have := ok.1 i
    by_cases h : k = i
    · simpa [replace,h] using limits.1
    by_cases g : k = j
    · subst k
      simp only [replace,ne.symm,↓reduceIte]
      omega
    simpa [replace,h,g] using ok.1 k
  · have unique : [i,j].Nodup := by simp [ne]
    have same (k) (hk : k ∈ (List.finRange m).filter (fun k => !decide (k ∈ [i,j]))) :
        replace i j x b k = x k := by
      simp at hk
      simp [replace,hk]
    rw [← ok.2, total_eq_partial_add unique,total_eq_partial_add unique x,
      List.map_congr_left same]
    simp [replace,ne.symm]
    omega

private theorem replacement_injective {b d : Nat} (ne : i ≠ j)
    (_le : b ≤ x j) (ld : d ≤ y j) (same : replace i j x b = replace i j y d)
    (hj : x j = y j) : x = y := by
  have hi := congrFun same i
  have h := congrFun same j
  simp [replace,ne.symm] at hi h
  funext k
  by_cases u : k = i
  · rw [u]; omega
  by_cases v : k = j
  · rw [v]; exact hj
  simpa [replace,u,v] using congrFun same k

/-- The new rows agree with the old ones away from i,j. The tags are
original inputs, with the same answers on the common positions W. -/
structure Exchange (P : Row m → Prop) (s : Row m → Row m) (c : Row m) (R : Nat)
    (i j : Fin m) (W : List (Fin m)) (u tag : Row m → Row m) : Prop where
  valid : ∀ x, P x → Feasible c R (u x)
  off : ∀ x, P x → ∀ k, k ≠ i → k ≠ j → u x k = s x k
  stays : ∀ x, P x → P (tag x)
  common : ∀ x, P x → Agree W (s (tag x)) (s x)
  inject : ∀ x y, P x → P y → u x = u y → s x = s y
  reply : ∀ x y, P x → P y → Agree W (s (tag x)) (s (tag y)) →
    s (tag x) j = s (tag y) j → u x i = u y i

private theorem label_exists (c : Row m) (i j : Fin m) (W : List (Fin m))
    (P : Row m → Prop) (s : Row m → Row m) (ok : ∀ x, P x → Feasible c R (s x)) (x : Row m) :
    ∃ y, P x → P y ∧ Agree W (s y) (s x) ∧
        (if (values P s W j (c j) x).length ≤ c i+1 then s y j = s x j
         else (values P s W j (c j) x).idxOf (s y j) = s x i) := by
  let L := values P s W j (c j) x
  by_cases hx : P x
  · by_cases small : L.length ≤ c i+1
    · exact ⟨x,fun _ => ⟨hx,refl _ _,by rw [ite_eq_left small]⟩⟩
    have le := (ok x hx).1 i
    have inRange : s x i < L.length := by omega
    have mem := List.getElem_mem inRange
    obtain ⟨y,hy,agree,eq⟩ := of_decide_eq_true (List.mem_filter.mp mem).2
    refine ⟨y,fun _ => ⟨hy,sym agree,?_⟩⟩
    rw [ite_eq_right small,eq]
    have unique : L.Nodup := List.filter_sublist.nodup List.nodup_range
    exact unique.idxOf_getElem _ inRange
  exact ⟨x,fun h => (hx h).elim⟩

theorem exchange (P : Row m → Prop) (s : Row m → Row m) (c : Row m)
    (R : Nat) (i j : Fin m) (W : List (Fin m))
    (ok : ∀ x, P x → Feasible c R (s x)) (ne : i ≠ j)
    (small : c i ≤ c j) (hi : i ∉ W) (hj : j ∉ W) :
    ∃ u tag, Exchange P s c R i j W u tag := by
  let L := values P s W j (c j)
  let b := fun x => compress (L x) (c i) (c j) (s x j)
  let u := fun x => if (L x).length ≤ c i+1 then replace i j (s x) (b x) else s x
  let tag := fun x => Classical.choose (label_exists c i j W P s ok x)
  have tagSpec (x) (hx : P x) := Classical.choose_spec (label_exists c i j W P s ok x) hx
  have tagEq (x) (hx : P x) : if (L x).length ≤ c i+1 then s (tag x) j = s x j
      else (L x).idxOf (s (tag x) j) = s x i := (tagSpec x hx).2.2
  have same (x) (hx : P x) : Agree W (s (tag x)) (s x) := (tagSpec x hx).2.1
  have ord (x) : (L x).Pairwise (· < ·) := ordered _ _ _ _ _ _
  have mem (x) (hx : P x) : s x j ∈ L x := contains hx (ok x hx)
  have limits (x) (hx : P x) (few : (L x).length ≤ c i+1) :=
    compressed (ord x) (mem x hx) few small ((ok x hx).1 j)
  have off (x) (k) (ki : k ≠ i) (kj : k ≠ j) : u x k = s x k := by
    unfold u
    split <;> simp [replace,ki,kj]
  refine ⟨u,tag,?_,fun x _ => off x,fun x hx => (tagSpec x hx).1,same,?_,?_⟩
  · intro x hx
    unfold u
    split
    · rename_i few
      exact replace_ok (ok x hx) ne (limits x hx few)
    exact ok x hx
  · intro x y hx hy eq
    have agree : Agree W (s x) (s y) := by
      intro k hk
      have ki : k ≠ i := fun e => hi (e ▸ hk)
      have kj : k ≠ j := fun e => hj (e ▸ hk)
      rw [← off x k ki kj,← off y k ki kj,eq]
    have sameL : L x = L y := same_values agree
    by_cases few : (L x).length ≤ c i+1
    · have fewY : (L y).length ≤ c i+1 := sameL ▸ few
      change (if (L x).length ≤ c i+1 then _ else _) =
        (if (L y).length ≤ c i+1 then _ else _) at eq
      rw [ite_eq_left few,ite_eq_left fewY] at eq
      apply replacement_injective ne (limits x hx few).2.1 (limits y hy fewY).2.1 eq
      have hb : b x = b y := by simpa [replace] using congrFun eq i
      unfold b at hb
      rw [sameL] at hb
      exact compress_inj (ord y) (sameL ▸ mem x hx) (mem y hy) hb
    simpa only [u,← sameL,ite_eq_right few] using eq
  · intro x y hx hy agree equal
    have common := trans (sym (same x hx)) (trans agree (same y hy))
    have sameL : L x = L y := same_values common
    have a := tagEq x hx
    have d := tagEq y hy
    rw [← sameL] at d
    by_cases few : (L x).length ≤ c i+1
    · rw [ite_eq_left few] at a d
      have val : s x j = s y j := a.symm.trans (equal.trans d)
      simp only [u,b,← sameL,ite_eq_left few,replace,↓reduceIte,val]
    rw [ite_eq_right few] at a d
    rw [equal] at a
    simpa only [u,← sameL,ite_eq_right few] using a.symm.trans d

#print axioms exchange

end
end Transfers.Balance
