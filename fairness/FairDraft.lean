import Init

/-!
# Universal EFX for short drafts with agent-specific rank scores

All ranks, goods, agent names and turns are zero-based. The positions of an
agent are a list in chronological order. A smaller rank is better.
-/

namespace FairDraft

/-- A permutation of the first m natural numbers, extended by the identity. -/
structure Perm (m : Nat) where
  toFun : Nat → Nat
  inv : Nat → Nat
  left : ∀ x, inv (toFun x) = x
  right : ∀ x, toFun (inv x) = x
  fix : ∀ x, m ≤ x → toFun x = x

variable {m n : Nat}

namespace Perm

instance : CoeFun (Perm m) (fun _ => Nat → Nat) := ⟨Perm.toFun⟩

theorem inj (r : Perm m) : Function.Injective r := by
  intro x y h
  simpa only [r.left] using congrArg r.inv h

theorem inv_inj (r : Perm m) : Function.Injective r.inv := by
  intro x y h
  simpa only [r.right] using congrArg r h

theorem lt (r : Perm m) {t : Nat} (ht : t < m) : r t < m := by
  apply Nat.lt_of_not_ge
  intro h
  have := r.inj (r.fix (r t) h)
  omega

theorem inv_lt (r : Perm m) {t : Nat} (ht : t < m) : r.inv t < m := by
  apply Nat.lt_of_not_ge
  intro h
  have he := r.fix (r.inv t) h
  rw [r.right] at he
  omega

def id (m : Nat) : Perm m where
  toFun x := x
  inv x := x
  left _ := rfl
  right _ := rfl
  fix _ _ := rfl

def comp (r p : Perm m) : Perm m where
  toFun x := r (p x)
  inv x := p.inv (r.inv x)
  left x := by simp only [r.left, p.left]
  right x := by simp only [p.right, r.right]
  fix x hx := by rw [p.fix x hx, r.fix x hx]

@[simp] theorem id_apply (x : Nat) : id m x = x := rfl

@[simp] theorem comp_apply (r p : Perm m) (x : Nat) :
    r.comp p x = r (p x) := rfl

private def flipAt (x y t : Nat) := if t = x then y else if t = y then x else t

private theorem flip_twice (x y t : Nat) : flipAt x y (flipAt x y t) = t := by
  unfold flipAt
  repeat' (first | split | omega)

def swap {x y : Nat} (hx : x < m) (hy : y < m) : Perm m where
  toFun := flipAt x y
  inv := flipAt x y
  left := flip_twice x y
  right := flip_twice x y
  fix t ht := by unfold flipAt; split <;> first | omega | (split <;> omega)

variable {x y t : Nat}

@[simp] theorem swap_left (hx : x < m) (hy : y < m) : swap hx hy x = y := by
  simp [swap, flipAt]

theorem swap_other (hx : x < m) (hy : y < m) (h : t ≠ x) (h' : t ≠ y) :
    swap hx hy t = t := by
  simp [swap, flipAt, h, h']

theorem swap_ge (hx : x < m) (hy : y < m) (h : x ≤ y) (h' : x ≤ t) :
    x ≤ swap hx hy t := by
  change x ≤ flipAt x y t
  unfold flipAt
  split <;> first | omega | (split <;> omega)

/-- Any three distinct goods can occupy the first three ranks in a specified order. -/
theorem top_three (hm : 3 ≤ m) (hx : x < m) (hy : y < m) (ht : t < m)
    (hxy : x ≠ y) (hxt : x ≠ t) (hyt : y ≠ t) :
    ∃ r : Perm m, r x = 0 ∧ r y = 1 ∧ r t = 2 := by
  let r := swap hx (show 0 < m by omega)
  have rx : r x = 0 := swap_left _ _
  have ry : r y ≠ 0 := fun e => hxy (r.inj (rx.trans e.symm))
  let p := (swap (r.lt hy) (show 1 < m by omega)).comp r
  have px : p x = 0 := by
    unfold p
    rw [comp_apply, rx, swap_other _ _ (Ne.symm ry) (by decide)]
  have py : p y = 1 := by simp [p]
  have pt : p t ≠ 0 := fun e => hxt (p.inj (px.trans e.symm))
  have pt' : p t ≠ 1 := fun e => hyt (p.inj (py.trans e.symm))
  refine ⟨(swap (p.lt ht) (show 2 < m by omega)).comp p, ?_, ?_, by simp⟩
  · rw [comp_apply, px, swap_other _ _ (Ne.symm pt) (by decide)]
  · rw [comp_apply, py, swap_other _ _ (Ne.symm pt') (by decide)]

private theorem nodup_map {f : Nat → Nat} (hf : Function.Injective f)
    {l : List Nat} (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hl⟩
    intro h
    obtain ⟨b, hb, he⟩ := List.mem_map.mp h
    exact ha ((hf he) ▸ hb)

/-- Every strictly better rank must have occurred on one of the t earlier turns. -/
theorem rank_bound (r : Perm m) (ht : t < m)
    (h : ∀ u, t ≤ u → u < m → r t ≤ r u) : r t ≤ t := by
  have hs : (List.range (r t)).map r.inv ⊆ List.range t := by
    intro u hu
    obtain ⟨v, hv, hvu⟩ := List.mem_map.mp hu
    subst u
    have hv' := List.mem_range.mp hv
    have hv'' := r.inv_lt (Nat.lt_trans hv' (r.lt ht))
    apply List.mem_range.mpr
    apply Nat.lt_of_not_ge
    intro htv
    have hh := h _ htv hv''
    rw [r.right] at hh
    omega
  simpa using (nodup_map r.inv_inj List.nodup_range).length_le_of_subset hs

end Perm

/-- Only w 0 through w (m−1) are used. The input can omit agents. -/
abbrev Word (n : Nat) := Nat → Fin n

abbrev Profile (n m : Nat) := Fin n → Perm m

/-- A named good is available when no earlier turn picked it. -/
def Available (π : Perm m) (t g : Nat) : Prop :=
  g < m ∧ ∀ u, u < t → π u ≠ g

/-- The good picked on each turn is best among the available named goods. -/
def Sincere (w : Word n) (ρ : Profile n m) (π : Perm m) : Prop :=
  ∀ t, t < m → ∀ g, Available π t g → ρ (w t) (π t) ≤ ρ (w t) g

theorem available_iff (π : Perm m) (t g : Nat) :
    Available π t g ↔ ∃ u, t ≤ u ∧ u < m ∧ π u = g := by
  constructor
  · rintro ⟨hg, h⟩
    exact ⟨π.inv g, Nat.le_of_not_gt (fun he => h _ he (π.right g)),
      π.inv_lt hg, π.right g⟩
  · rintro ⟨u, htu, hu, rfl⟩
    refine ⟨π.lt hu, fun v hv he => ?_⟩
    have := π.inj he
    omega

theorem sincere_iff (w : Word n) (ρ : Profile n m) (π : Perm m) :
    Sincere w ρ π ↔
      ∀ t u, t ≤ u → u < m → ρ (w t) (π t) ≤ ρ (w t) (π u) := by
  constructor
  · intro h t u htu hu
    exact h t (by omega) _ ((available_iff _ _ _).mpr ⟨u, htu, hu, rfl⟩)
  · intro h t _ g hg
    obtain ⟨u, htu, hu, rfl⟩ := (available_iff _ _ _).mp hg
    exact h t u htu hu

private theorem argmin (f : Nat → Nat) {k : Nat} (hk : k < m) :
    ∃ p, k ≤ p ∧ p < m ∧ ∀ u, k ≤ u → u < m → f p ≤ f u := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases e : k = m
    · refine ⟨m, by omega, by omega, ?_⟩
      intro u hu h
      have : u = m := by omega
      rw [this]
      exact Nat.le_refl _
    · obtain ⟨p, hp, hp', h⟩ := ih (by omega)
      by_cases hpmin : f p ≤ f m
      · refine ⟨p, hp, by omega, ?_⟩
        intro u hu hu'
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu') with lt | rfl
        · exact h u hu lt
        · exact hpmin
      · refine ⟨m, by omega, by omega, ?_⟩
        intro u hu hu'
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu') with lt | rfl
        · exact Nat.le_trans (by omega) (h u hu lt)
        · exact Nat.le_refl _

/-- Extend a sincere prefix by swapping a best remaining good into the next slot. -/
theorem run_exists (w : Word n) (ρ : Profile n m) : ∃ π, Sincere w ρ π := by
  suffices ∀ k, k ≤ m → ∃ π : Perm m,
      ∀ t, t < k → ∀ u, t ≤ u → u < m → ρ (w t) (π t) ≤ ρ (w t) (π u) by
    obtain ⟨π, h⟩ := this m (Nat.le_refl _)
    exact ⟨π, (sincere_iff w ρ π).mpr (fun t u htu hu => h t (by omega) u htu hu)⟩
  intro k
  induction k with
  | zero => exact fun _ => ⟨Perm.id m, fun t ht => by omega⟩
  | succ k ih =>
    intro hk
    have hkm : k < m := by omega
    obtain ⟨π, h⟩ := ih (by omega)
    obtain ⟨p, hkp, hpm, hmin⟩ := argmin (fun u => ρ (w k) (π u)) hkm
    let τ := Perm.swap hkm hpm
    have fixed : ∀ u, u < k → τ u = u :=
      fun u hu => Perm.swap_other _ _ (by omega) (by omega)
    have later : ∀ u, k ≤ u → k ≤ τ u := fun _ hu => Perm.swap_ge _ _ hkp hu
    refine ⟨π.comp τ, ?_⟩
    intro t ht u htu hu
    rw [Perm.comp_apply, Perm.comp_apply]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with htk | rfl
    · rw [fixed t htk]
      apply h t htk _ _ (τ.lt hu)
      rcases Nat.lt_or_ge u k with hl | hl
      · rwa [fixed u hl]
      · exact Nat.le_trans (by omega) (later u hl)
    · have he : τ t = p := Perm.swap_left _ _
      rw [he]
      exact hmin _ (later u htu) (τ.lt hu)

/-- Strict rankings give a unique sequence of picks. -/
theorem run_unique {w : Word n} {ρ : Profile n m} {π τ : Perm m}
    (hπ : Sincere w ρ π) (hτ : Sincere w ρ τ) :
    ∀ t, t < m → π t = τ t := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht
    have h₁ : Available π t (τ t) := by
      refine ⟨τ.lt ht, fun u hu he => ?_⟩
      rw [ih u hu (by omega)] at he
      exact (Nat.ne_of_lt hu) (τ.inj he)
    have h₂ : Available τ t (π t) := by
      refine ⟨π.lt ht, fun u hu he => ?_⟩
      rw [← ih u hu (by omega)] at he
      exact (Nat.ne_of_lt hu) (π.inj he)
    exact (ρ (w t)).inj (Nat.le_antisymm (hπ t ht _ h₁) (hτ t ht _ h₂))

/-- The observer's ranking when goods are renamed by time of acquisition. -/
def Admissible (w : Word n) (i : Fin n) (r : Perm m) : Prop :=
  ∀ t, w t = i → ∀ u, t ≤ u → u < m → r t ≤ r u

theorem admissible_of_run {w : Word n} {ρ : Profile n m} {π : Perm m}
    (h : Sincere w ρ π) (i : Fin n) : Admissible w i ((ρ i).comp π) := by
  intro t hw u htu hu
  rw [← hw]
  exact (sincere_iff w ρ π).mp h t u htu hu

/-- One observer ranking is enough to produce a full profile and an actual run. -/
theorem realize {w : Word n} {i : Fin n} {r : Perm m} (h : Admissible w i r) :
    ∃ ρ : Profile n m, ρ i = r ∧ Sincere w ρ (Perm.id m) := by
  refine ⟨fun j => if j = i then r else Perm.id m, by simp, ?_⟩
  apply (sincere_iff _ _ _).mpr
  intro t u htu hu
  by_cases hti : w t = i
  · simpa [hti] using h t hti u htu hu
  · simpa [hti] using htu

/-- The chronological list of turns owned by i. -/
def turns (m : Nat) (w : Word n) (i : Fin n) : List Nat :=
  (List.range m).filter fun t => w t == i

variable {w : Word n} {i j : Fin n} {t p q : Nat}

@[simp] theorem mem_turns : t ∈ turns m w i ↔ t < m ∧ w t = i := by
  simp [turns]

theorem turns_ordered (m : Nat) (w : Word n) (i : Fin n) :
    (turns m w i).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

theorem first_two {xs : List Nat} (h : turns m w i = p :: q :: xs) :
    p < q ∧ q < m ∧ w p = i ∧ w q = i := by
  have hp : p < m ∧ w p = i := mem_turns.mp (by rw [h]; simp)
  have hq : q < m ∧ w q = i := mem_turns.mp (by rw [h]; simp)
  have ord := turns_ordered m w i
  rw [h] at ord
  exact ⟨(List.pairwise_cons.mp ord).1 q (by simp), hq.1, hp.2, hq.2⟩

theorem singleton_turn (h : turns m w i = [p]) : p < m ∧ w p = i :=
  mem_turns.mp (by rw [h]; simp)

theorem turns_shorter {d : Nat} (hd : d ≤ m) (w : Word n) (i : Fin n) :
    turns d w i ⊆ turns m w i := by
  intro u hu
  obtain ⟨hu, he⟩ := mem_turns.mp hu
  exact mem_turns.mpr ⟨Nat.lt_of_lt_of_le hu hd, he⟩

theorem turns_length_mono {d : Nat} (hd : d ≤ m) (w : Word n) (i : Fin n) :
    (turns d w i).length ≤ (turns m w i).length :=
  List.Nodup.length_le_of_subset (List.nodup_range.filter _) (turns_shorter hd w i)

/-- An ordered additive scale. Comparisons in this proof only need a preorder,
a two-sided zero and monotonicity of addition. Sums are in chronological order. -/
class Scale (α : Type) [Zero α] [Add α] [LE α] : Prop where
  refl : ∀ a : α, a ≤ a
  trans : ∀ {a b c : α}, a ≤ b → b ≤ c → a ≤ c
  add_zero : ∀ a : α, a + 0 = a
  zero_add : ∀ a : α, 0 + a = a
  add_mono : ∀ {a b c d : α}, a ≤ b → c ≤ d → a + c ≤ b + d

instance : Scale Nat where
  refl := Nat.le_refl
  trans := Nat.le_trans
  add_zero := Nat.add_zero
  zero_add := Nat.zero_add
  add_mono := Nat.add_le_add

variable {α : Type} [Zero α] [Add α] [LE α] [Scale α]

/-- Agent-specific rows. Values outside the first m ranks are unused. -/
structure Scores (α : Type) [Zero α] [LE α] (n m : Nat) where
  a : Fin n → Nat → α
  pos : ∀ i r, r < m → 0 ≤ a i r ∧ ¬ a i r ≤ 0
  decr : ∀ i r s, r < s → s < m → a i s ≤ a i r ∧ ¬ a i r ≤ a i s

/-- Additive value of a list of goods, under a good-to-rank map. -/
def value (a : Nat → α) (r : Perm m) (xs : List Nat) : α :=
  (xs.map fun g => a (r g)).sum

/-- Named goods actually acquired by i during π. -/
def bundle (w : Word n) (π : Perm m) (i : Fin n) :=
  (turns m w i).map π

/-- Universal EFX, over all independent preferences, sincere runs,
ordered pairs of distinct agents and individual goods that can be removed. -/
def Universal (A : Scores α n m) (w : Word n) : Prop :=
  ∀ (ρ : Profile n m) (π : Perm m), Sincere w ρ π →
    ∀ i j, i ≠ j → ∀ g ∈ bundle w π j,
      value (A.a i) (ρ i) ((bundle w π j).erase g) ≤ value (A.a i) (ρ i) (bundle w π i)

/-- Equivalent observer-by-observer test, using times as names of goods. -/
def ObserverTest (A : Scores α n m) (w : Word n) : Prop :=
  ∀ i (r : Perm m), Admissible w i r →
    ∀ j, i ≠ j → ∀ t ∈ turns m w j,
      value (A.a i) r ((turns m w j).erase t) ≤ value (A.a i) r (turns m w i)

private theorem erase_map (π : Perm m) (xs : List Nat) (t : Nat) :
    (xs.map π).erase (π t) = (xs.erase t).map π := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x = t
    · subst x
      simp
    · have h' : π x ≠ π t := fun e => h (π.inj e)
      rw [List.map_cons, List.erase_cons_tail (by simpa using h'),
        List.erase_cons_tail (by simpa using h), List.map_cons, ih]

omit [LE α] [Scale α] in
private theorem value_map (a : Nat → α) (r π : Perm m) (xs : List Nat) :
    value a r (xs.map π) = value a (r.comp π) xs := by
  simp [value, List.map_map, Function.comp_def]

variable {A : Scores α n m}

omit [Scale α] in
theorem universal_iff_observer :
    Universal A w ↔ ObserverTest A w := by
  constructor
  · intro h i r hr j hij t ht
    obtain ⟨ρ, he, hs⟩ := realize hr
    have h' := h ρ (Perm.id m) hs i j hij t (by simpa [bundle] using ht)
    simpa [bundle, he, Perm.id] using h'
  · intro h ρ π hs i j hij g hg
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hg
    unfold bundle
    rw [erase_map, value_map, value_map]
    exact h i _ (admissible_of_run hs i) j hij t ht

/-! ## Counting the turns of an arbitrary word -/

private theorem sum_map_add (xs : List (Fin n)) (f g : Fin n → Nat) :
    (xs.map (fun i => f i + g i)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem one_hot (xs : List (Fin n)) (hd : xs.Nodup) (j : Fin n)
    (k : Nat) :
    (xs.map (fun i => if j = i then k else 0)).sum = if j ∈ xs then k else 0 := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨h, hd⟩ := List.nodup_cons.mp hd
    simp only [List.map_cons, List.sum_cons, ih hd, List.mem_cons]
    by_cases e : j = i
    · simp [e, h]
    · simp [e]

private theorem sum_const (xs : List (Fin n)) (k : Nat) :
    (xs.map fun _ => k).sum = xs.length * k := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, ih]
    omega

/-- Each turn contributes once to the total over all agents. -/
theorem total_turns (m : Nat) (w : Word n) :
    ((List.finRange n).map (fun i => (turns m w i).length)).sum = m := by
  induction m with
  | zero => simp [turns, sum_const]
  | succ m ih =>
    have e : (fun i => (turns (m+1) w i).length) =
        (fun i => (turns m w i).length + if w m = i then 1 else 0) := by
      funext i
      by_cases h : w m = i <;> simp [turns, List.range_succ, h]
    rw [e, sum_map_add _ (fun i => (turns m w i).length)
      (fun i => if w m = i then 1 else 0), ih, one_hot _ (List.nodup_finRange n)]
    simp

private theorem sum_le (xs : List (Fin n)) (f : Fin n → Nat) (k : Nat)
    (h : ∀ i, f i ≤ k) : (xs.map f).sum ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := h i
    omega

private theorem sum_ge (xs : List (Fin n)) (f : Fin n → Nat) (k : Nat)
    (h : ∀ i, k ≤ f i) : xs.length * k ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := h i
    omega

private theorem sum_extra (xs : List (Fin n)) (f : Fin n → Nat) (k : Nat)
    (h : ∀ i, k ≤ f i) (j : Fin n) (hj : j ∈ xs) :
    xs.length * k + f j ≤ (xs.map f).sum + k := by
  induction xs with
  | nil => simp at hj
  | cons i xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    rcases List.mem_cons.mp hj with rfl | hj
    · have := sum_ge xs f k h
      omega
    · have := h i
      have := ih hj
      omega

private theorem quota_extra (k : Nat) (h : ∀ i, k ≤ (turns m w i).length) (j : Fin n) :
    n * k + (turns m w j).length ≤ m + k := by
  have hh := sum_extra (List.finRange n) (fun i => (turns m w i).length)
    k h j (List.mem_finRange j)
  rwa [total_turns, List.length_finRange] at hh

private theorem exists_multi (w : Word n) (hm : n < m) :
    ∃ j, 2 ≤ (turns m w j).length := by
  apply Classical.byContradiction
  intro h
  have hall : ∀ j, (turns m w j).length ≤ 1 :=
    fun j => Nat.le_of_not_gt (fun he => h ⟨j, he⟩)
  have hh := sum_le (List.finRange n) (fun i => (turns m w i).length) 1 hall
  rw [total_turns, List.length_finRange] at hh
  omega

private theorem length_two {xs : List Nat} (h : xs.length = 2) :
    ∃ p q, xs = [p, q] := by
  cases xs with
  | nil => simp at h
  | cons p xs =>
    have hh : xs.length = 1 := by simpa using h
    obtain ⟨q, rfl⟩ := List.length_eq_one_iff.mp hh
    exact ⟨p, q, rfl⟩

private theorem at_least_two {xs : List Nat} (h : 2 ≤ xs.length) :
    ∃ p q ys, xs = p :: q :: ys := by
  cases xs with
  | nil => simp at h
  | cons p xs =>
    cases xs with
    | nil => simp at h
    | cons q ys => exact ⟨p, q, ys, rfl⟩

/-! ## Score bounds and local witnesses -/

open Scale

theorem Scores.antitone (A : Scores α n m) (i : Fin n) {p q : Nat}
    (hpq : p ≤ q) (hq : q < m) : A.a i q ≤ A.a i p := by
  rcases Nat.lt_or_eq_of_le hpq with h | rfl
  · exact (A.decr i p q h hq).1
  · exact Scale.refl _

variable {r : Perm m}

theorem score_bound (A : Scores α n m) (hr : Admissible w i r)
    (ht : t < m) (hti : w t = i) : A.a i t ≤ A.a i (r t) :=
  A.antitone i (r.rank_bound ht (hr t hti)) ht

theorem sincere_score_bound (A : Scores α n m)
    {ρ : Profile n m} {π : Perm m} (hs : Sincere w ρ π)
    (ht : t < m) : A.a (w t) t ≤ A.a (w t) (ρ (w t) (π t)) :=
  score_bound A (admissible_of_run hs (w t)) ht rfl

omit [LE α] [Scale α] in
@[simp] theorem value_nil (a : Nat → α) (r : Perm m) : value a r [] = 0 := rfl

omit [LE α] [Scale α] in
theorem value_cons (a : Nat → α) (r : Perm m) (p : Nat) (xs : List Nat) :
    value a r (p :: xs) = a (r p) + value a r xs := rfl

@[simp] theorem value_one (a : Nat → α) (r : Perm m) (p : Nat) :
    value a r [p] = a (r p) := by rw [value_cons, value_nil, Scale.add_zero]

@[simp] theorem value_two (a : Nat → α) (r : Perm m) (p q : Nat) :
    value a r [p, q] = a (r p) + a (r q) := by rw [value_cons, value_one]

private theorem le_add_right {x y : α} (hy : 0 ≤ y) : x ≤ x + y := by
  have h := add_mono (Scale.refl x) hy
  rwa [Scale.add_zero] at h

private theorem nonneg (A : Scores α n m) (i : Fin n) (r : Perm m) (xs : List Nat)
    (h : ∀ u ∈ xs, u < m) : 0 ≤ value (A.a i) r xs := by
  induction xs with
  | nil => exact Scale.refl _
  | cons x xs ih =>
    rw [value_cons]
    apply Scale.trans (A.pos i _ (r.lt (h x (by simp)))).1
    exact le_add_right (ih fun u hu => h u (List.mem_cons_of_mem x hu))

private theorem turns_nonneg (A : Scores α n m) (w : Word n) (i : Fin n)
    (r : Perm m) : 0 ≤ value (A.a i) r (turns m w i) :=
  nonneg A i r _ (fun _ h => (mem_turns.mp h).1)

private theorem all_admissible_id (w : Word n) (i : Fin n) :
    Admissible w i (Perm.id m) := fun _ _ _ h _ => h

private theorem singleton_admissible (hi : turns m w i = [p])
    (hr : r p = 0) : Admissible w i r := by
  intro t ht u htu hu
  have hm : t ∈ turns m w i := mem_turns.mpr ⟨by omega, ht⟩
  rw [hi] at hm
  rw [List.mem_singleton.mp hm, hr]
  exact Nat.zero_le _

/-- The extra strict inequality is imposed only when a third pick is possible
after all n agents have been shown to participate. -/
def Gap (A : Scores α n m) : Prop :=
  n + 2 ≤ m → ∀ i, ¬ A.a i 1 + A.a i 2 ≤ A.a i 0

/-- An absent agent fails a comparison against any multi-picker. -/
theorem present (h : ObserverTest A w) (hm : n < m) (i : Fin n) :
    1 ≤ (turns m w i).length := by
  obtain ⟨j, hj⟩ := exists_multi w hm
  apply Nat.le_of_not_gt
  intro he
  have hi : turns m w i = [] := List.length_eq_zero_iff.mp (by omega)
  have hij : i ≠ j := by intro e; subst j; omega
  obtain ⟨p, q, xs, e⟩ := at_least_two hj
  have hq := (first_two e).2.1
  have hh := h i _ (all_admissible_id w i) j hij p (by rw [e]; simp)
  rw [hi, e, List.erase_cons_head, value_nil, value_cons, Perm.id_apply] at hh
  have hx : ∀ u ∈ xs, u < m := by
    intro u hu
    exact (mem_turns.mp (show u ∈ turns m w j by rw [e]; simp [hu])).1
  exact (A.pos i q hq).2 (Scale.trans (le_add_right (nonneg A i _ xs hx)) hh)

/-- A singleton can make its own pick first and the first two target picks
second and third. Deleting the target's third pick then violates EFX. -/
private theorem no_triple (h : ObserverTest A w) (good : ¬ A.a i 1 + A.a i 2 ≤ A.a i 0)
    (hi : turns m w i = [t]) {z : Nat} {xs : List Nat}
    (hj : turns m w j = p :: q :: z :: xs) : False := by
  obtain ⟨ht, wt⟩ := singleton_turn hi
  obtain ⟨hpq, hq, wp, wq⟩ := first_two hj
  have hd : i ≠ j := by
    intro e
    rw [← e, hi] at hj
    simp at hj
  have htp : t ≠ p := fun e => hd (wt.symm.trans ((congrArg w e).trans wp))
  have htq : t ≠ q := fun e => hd (wt.symm.trans ((congrArg w e).trans wq))
  have hord := turns_ordered m w j
  rw [hj] at hord
  have hqz := (List.pairwise_cons.mp (List.pairwise_cons.mp hord).2).1 z (by simp)
  have hz : z < m := (mem_turns.mp (show z ∈ turns m w j by rw [hj]; simp)).1
  obtain ⟨r, rt, rp, rq⟩ :=
    Perm.top_three (by omega) ht (by omega : p < m) hq htp htq (by omega)
  have hh := h i r (singleton_admissible hi rt) j hd z (by rw [hj]; simp)
  have hx : ∀ u ∈ xs, u < m := by
    intro u hu
    exact (mem_turns.mp (show u ∈ turns m w j by rw [hj]; simp [hu])).1
  rw [hi, hj, value_one, rt, List.erase_cons_tail (by simp; omega),
    List.erase_cons_tail (by simp; omega), List.erase_cons_head, value_cons,
    value_cons, rp, rq] at hh
  exact good (Scale.trans (add_mono (Scale.refl _)
    (le_add_right (nonneg A i r xs hx))) hh)

/-- At most 2n−m agents may fail the extra inequality when m ≥ n+2.
A short list covering all exceptions avoids assuming decidable score order. -/
def SparseGap (A : Scores α n m) : Prop :=
  n + 2 ≤ m → ∃ bad : List (Fin n), bad.length ≤ 2 * n - m ∧
    ∀ i, A.a i 1 + A.a i 2 ≤ A.a i 0 → i ∈ bad

omit [Scale α] in
theorem Gap.sparse (h : Gap A) : SparseGap A :=
  fun hm => ⟨[], Nat.zero_le _, fun i he => False.elim (h hm i he)⟩

private theorem count_as_sum (L : List (Fin n)) (P : Fin n → Bool) :
    (L.map fun i => if P i then 1 else 0).sum = (L.filter P).length := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    by_cases he : P i = true <;> simp [he, ih, Nat.add_comm]

/-- Give every singleton one extra counter. Every participating agent
now contributes at least two. A triple forces strictly more than 2n
counters, hence more than 2n−m singletons. -/
private theorem many_singles (hu : m ≤ 2 * n)
    (pos : ∀ i, 1 ≤ (turns m w i).length)
    (hj : 2 < (turns m w j).length) :
    2 * n - m < ((List.finRange n).filter fun i => (turns m w i).length == 1).length := by
  let P := fun i => (turns m w i).length == 1
  let f := fun i => (turns m w i).length + if P i then 1 else 0
  have hf : ∀ i, 2 ≤ f i := by
    intro i
    have := pos i
    simp only [f, P, beq_iff_eq]
    split <;> omega
  have he := sum_extra (List.finRange n) f 2 hf j (List.mem_finRange j)
  unfold f at he
  rw [sum_map_add _ (fun i => (turns m w i).length)
      (fun i => if P i then 1 else 0), count_as_sum, total_turns, List.length_finRange] at he
  unfold P at he
  omega

/-- No quotas are assumed. They follow from universal EFX, the length
bounds and the conditional gap assumption. -/
theorem quotas (h : ObserverTest A w) (gap : SparseGap A) (hm : n < m) (hu : m ≤ 2 * n)
    (j : Fin n) :
    (turns m w j).length = 1 ∨ (turns m w j).length = 2 := by
  have pos := present h hm
  have hpos := pos j
  by_cases hsmall : (turns m w j).length ≤ 2
  · omega
  have hbig : n + 2 ≤ m := by
    have := quota_extra 1 pos j
    omega
  obtain ⟨bad, hlen, hbad⟩ := gap hbig
  have hs : ∃ i, (turns m w i).length = 1 ∧ i ∉ bad := by
    apply Classical.byContradiction
    intro he
    let P := fun i => (turns m w i).length == 1
    have sub : (List.finRange n).filter P ⊆ bad := by
      intro i hi
      have hsingle : (turns m w i).length = 1 :=
        beq_iff_eq.mp (List.mem_filter.mp hi).2
      exact Classical.byContradiction (fun hnot => he ⟨i, hsingle, hnot⟩)
    have hle := List.Nodup.length_le_of_subset ((List.nodup_finRange n).filter P) sub
    have hlt := many_singles hu pos (show 2 < (turns m w j).length by omega)
    exact Nat.not_le_of_gt hlt (Nat.le_trans hle hlen)
  obtain ⟨i, hi, hgood⟩ := hs
  obtain ⟨t, ht⟩ := List.length_eq_one_iff.mp hi
  obtain ⟨p, q, xs, hj⟩ := at_least_two (show 2 ≤ (turns m w j).length by omega)
  cases xs with
  | nil => simp [hj] at hsmall
  | cons z xs => exact False.elim (no_triple h (fun e => hgood (hbad i e)) ht hj)

/-! ## The position test -/

/-- Zero-based first turn of the first two-pick agent in a word of the right form. -/
def cut (n m : Nat) := 2 * n - m

/-- Each agent appears once before the cut or twice from the cut onward.
The two positions in the second branch are automatically increasing. -/
def Form (m : Nat) (w : Word n) : Prop :=
  ∀ i, (∃ t, turns m w i = [t] ∧ t < cut n m) ∨
    (∃ p q, turns m w i = [p, q] ∧ cut n m ≤ p)

/-- The first double picker is exempt from the numerical condition. -/
def PositionTest (A : Scores α n m) (w : Word n) : Prop :=
  Form m w ∧ ∀ i p q, turns m w i = [p, q] → i ≠ w (cut n m) →
    A.a i 0 ≤ A.a i p + A.a i q

/-- Under common rankings, even the first of two earlier picks suffices
to defeat a late singleton after the second pick is removed. -/
theorem singleton_first (h : ObserverTest A w)
    (hi : turns m w i = [t]) (hj : turns m w j = [p, q]) : t < p := by
  obtain ⟨ht, wt⟩ := singleton_turn hi
  obtain ⟨hpq, _, wp, _⟩ := first_two hj
  have hij : i ≠ j := by
    intro e
    rw [← e, hi] at hj
    simp at hj
  have hne : t ≠ p := fun e => hij (wt.symm.trans ((congrArg w e).trans wp))
  have hh := h i _ (all_admissible_id w i) j hij q (by rw [hj]; simp)
  rw [hi, hj, List.erase_cons_tail (by simp; omega), List.erase_cons_head,
    value_one, value_one, Perm.id_apply, Perm.id_apply] at hh
  apply Nat.lt_of_not_ge
  intro hpt
  exact (A.decr i p t (by omega) ht).2 hh

private theorem prefix_sum (d m : Nat) (w : Word n) :
    ((List.finRange n).map fun i =>
      (turns d w i).length + (turns m w i).length).sum = d + m := by
  rw [sum_map_add _ (fun i => (turns d w i).length) (fun i => (turns m w i).length),
    total_turns, total_turns]

/-- Compare the full word to two prefixes. Through a singleton the prefix
length plus m is at most 2n. Just before a double picker's first turn it
is at least 2n. Both statements count every labelled agent. -/
theorem necessary_form (h : ObserverTest A w) (gap : SparseGap A)
    (hm : n < m) (hu : m ≤ 2 * n) : Form m w := by
  have hc := quotas h gap hm hu
  intro i
  rcases hc i with hi | hi
  · obtain ⟨t, ht⟩ := List.length_eq_one_iff.mp hi
    refine Or.inl ⟨t, ht, ?_⟩
    have htm := (singleton_turn ht).1
    have bound : ∀ j, (turns (t+1) w j).length + (turns m w j).length ≤ 2 := by
      intro j
      rcases hc j with hj | hj
      · have := turns_length_mono (show t+1 ≤ m by omega) w j
        omega
      · obtain ⟨p, q, hp⟩ := length_two hj
        have htp := singleton_first h ht hp
        have hpq := (first_two hp).1
        have e : turns (t+1) w j = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro u hu'
          have hu₁ := (mem_turns.mp hu').1
          have hu₂ := turns_shorter (show t+1 ≤ m by omega) w j hu'
          simp [hp] at hu₂
          omega
        simp [e, hj]
    have hh := sum_le (List.finRange n) _ 2 bound
    rw [prefix_sum, List.length_finRange] at hh
    unfold cut
    omega
  · obtain ⟨p, q, hp⟩ := length_two hi
    refine Or.inr ⟨p, q, hp, ?_⟩
    have bound : ∀ j, 2 ≤ (turns p w j).length + (turns m w j).length := by
      intro j
      rcases hc j with hj | hj
      · obtain ⟨t, ht⟩ := List.length_eq_one_iff.mp hj
        have htp := singleton_first h ht hp
        have hmem := mem_turns.mpr (And.intro htp (singleton_turn ht).2)
        have hn := List.length_pos_of_mem hmem
        omega
      · omega
    have hh := sum_ge (List.finRange n) _ 2 bound
    rw [prefix_sum, List.length_finRange] at hh
    unfold cut
    omega

theorem Form.single (hf : Form m w) (ht : turns m w i = [t]) : t < cut n m := by
  rcases hf i with ⟨u, hu, he⟩ | ⟨p, q, hp, _⟩
  · rw [ht] at hu
    have : t = u := by simpa using hu
    omega
  · rw [ht] at hp
    simp at hp

theorem Form.double (hf : Form m w) (hp : turns m w i = [p, q]) : cut n m ≤ p := by
  rcases hf i with ⟨u, hu, _⟩ | ⟨u, v, hu, he⟩
  · rw [hp] at hu
    simp at hu
  · rw [hp] at hu
    have : p = u ∧ q = v := by simpa using hu
    omega

theorem Form.first_double (hf : Form m w) (hm : n < m) :
    ∃ q, turns m w (w (cut n m)) = [cut n m, q] := by
  have hb : cut n m < m := by unfold cut; omega
  have he : cut n m ∈ turns m w (w (cut n m)) := mem_turns.mpr ⟨hb, rfl⟩
  rcases hf (w (cut n m)) with ⟨t, ht, hlt⟩ | ⟨p, q, hp, hge⟩
  · simp [ht] at he
    omega
  · have hpq := (first_two hp).1
    simp [hp] at he
    have hbc : p = cut n m := by omega
    exact ⟨q, hbc ▸ hp⟩

theorem Form.later (hf : Form m w) (hp : turns m w i = [p, q])
    (hi : i ≠ w (cut n m)) : cut n m < p := by
  have hge := hf.double hp
  have wp := (first_two hp).2.2.1
  have hne : p ≠ cut n m := fun e => hi (wp.symm.trans (congrArg w e))
  omega

/-- Count distinct agent labels with a specified number of turns. -/
def population (m : Nat) (w : Word n) (r : Nat) :=
  ((List.finRange n).filter fun i => (turns m w i).length == r).length

theorem Form.counts (hf : Form m w) :
    population m w 1 = 2*n - m ∧ population m w 2 = m - n := by
  let size := fun i => (turns m w i).length
  let P := fun i => size i == 1
  let Q := fun i => size i == 2
  have h1 : (fun i => size i + if P i then 1 else 0) = (fun _ => 2) := by
    funext i
    rcases hf i with ⟨_, he, _⟩ | ⟨_, _, he, _⟩ <;> simp [P, size, he]
  have h2 : (fun i => 1 + if Q i then 1 else 0) = size := by
    funext i
    rcases hf i with ⟨_, he, _⟩ | ⟨_, _, he, _⟩ <;> simp [Q, size, he]
  have s1 := congrArg (fun f : Fin n → Nat => ((List.finRange n).map f).sum) h1
  have s2 := congrArg (fun f : Fin n → Nat => ((List.finRange n).map f).sum) h2
  rw [sum_map_add _ size (fun i => if P i then 1 else 0), count_as_sum,
    sum_const, List.length_finRange] at s1
  rw [sum_map_add _ (fun _ => 1) (fun i => if Q i then 1 else 0), count_as_sum,
    sum_const, List.length_finRange] at s2
  have ht : ((List.finRange n).map size).sum = m := total_turns m w
  change ((List.finRange n).filter P).length = 2*n-m ∧
    ((List.finRange n).filter Q).length = m-n
  omega

/-! ## Necessity and sufficiency -/

/-- Swap the first rank with the rank of an already gone good.
This is a different permutation from a stable move to the front, but
all ranks from the observer's first turn onward are unchanged. -/
private theorem admissible_swap {b : Nat} (hb : b < m) (h0 : 0 < m)
    (h : ∀ t ∈ turns m w i, b < t) : Admissible w i (Perm.swap hb h0) := by
  intro t hti u htu hu
  have hbt := h t (mem_turns.mpr ⟨by omega, hti⟩)
  rw [Perm.swap_other _ _ (by omega : t ≠ b) (by omega),
    Perm.swap_other _ _ (by omega : u ≠ b) (by omega)]
  exact htu

/-- A later double picker can rank the first double picker's first good
at rank zero without improving either of her own chronological ranks. -/
theorem necessary_score (h : ObserverTest A w) (hf : Form m w) (hm : n < m)
    (hp : turns m w i = [p, q]) (hi : i ≠ w (cut n m)) :
    A.a i 0 ≤ A.a i p + A.a i q := by
  obtain ⟨u, hu⟩ := hf.first_double hm
  have hb : cut n m < m := by unfold cut; omega
  have h0 : 0 < m := by omega
  have hbp := hf.later hp hi
  have hpq := (first_two hp).1
  have hbu := (first_two hu).1
  have hbefore : ∀ t ∈ turns m w i, cut n m < t := by
    intro t ht
    simp [hp] at ht
    omega
  have hh := h i _ (admissible_swap hb h0 hbefore) _ hi u (by rw [hu]; simp)
  rw [hu, hp, List.erase_cons_tail (by simp; omega), List.erase_cons_head,
    value_one, value_two, Perm.swap_left,
    Perm.swap_other _ _ (by omega : p ≠ cut n m) (by omega),
    Perm.swap_other _ _ (by omega : q ≠ cut n m) (by omega)] at hh
  exact hh

theorem necessity (gap : SparseGap A) (hm : n < m) (hu : m ≤ 2 * n)
    (h : Universal A w) : PositionTest A w := by
  have test := universal_iff_observer.mp h
  have hf := necessary_form test gap hm hu
  exact ⟨hf, fun _ _ _ hp hi => necessary_score test hf hm hp hi⟩

/-- Either an early own pick was made with this target good available,
or the observer's two lower bounds already cover even the top score. -/
private theorem dominates (test : PositionTest A w) (hm : n < m)
    (hr : Admissible w i r) (ht : cut n m ≤ t) (htm : t < m) :
    A.a i (r t) ≤ value (A.a i) r (turns m w i) := by
  rcases test.1 i with ⟨u, hu, hlt⟩ | ⟨u, v, hu, _⟩
  · rw [hu, value_one]
    exact A.antitone i (hr u (singleton_turn hu).2 t (by omega) htm) (r.lt htm)
  · obtain ⟨huv, hv, wu, wv⟩ := first_two hu
    rw [hu, value_two]
    by_cases hi : i = w (cut n m)
    · obtain ⟨y, hy⟩ := test.1.first_double hm
      have he : u = cut n m ∧ v = y := by
        rw [hi, hy] at hu
        simpa using hu.symm
      have hut := hr u wu t (by omega) htm
      exact Scale.trans (A.antitone i hut (r.lt htm))
        (le_add_right (A.pos i _ (r.lt hv)).1)
    · exact Scale.trans (A.antitone i (Nat.zero_le _) (r.lt htm))
        (Scale.trans (test.2 i u v hu hi)
          (add_mono (score_bound A hr (by omega : u < m) wu) (score_bound A hr hv wv)))

/-- This direction requires no extra inequality on ranks two and three. -/
theorem sufficiency (hm : n < m) (test : PositionTest A w) : Universal A w := by
  apply universal_iff_observer.mpr
  intro i r hr j _ t ht
  rcases test.1 j with ⟨u, hu, _⟩ | ⟨u, v, hu, hge⟩
  · rw [hu] at ht ⊢
    rw [List.mem_singleton.mp ht, List.erase_cons_head, value_nil]
    exact turns_nonneg A w i r
  · obtain ⟨huv, hv, _, _⟩ := first_two hu
    rw [hu] at ht ⊢
    have htv : t = u ∨ t = v := by simpa using ht
    rcases htv with rfl | rfl
    · rw [List.erase_cons_head, value_one]
      exact dominates test hm hr (by omega) hv
    · rw [List.erase_cons_tail (by simp; omega), List.erase_cons_head, value_one]
      exact dominates test hm hr hge (by omega)

/-- Stronger version allowing a list of at most 2n−m exceptions. -/
theorem universal_iff_position_sparse (hm : n < m) (hu : m ≤ 2 * n) (gap : SparseGap A) :
    Universal A w ↔ PositionTest A w :=
  ⟨necessity gap hm hu, sufficiency hm⟩

/-- Main theorem. A word is universally EFX exactly when its singleton
prefix and all nonexempt pairs pass the position test.
No lower bound n ≥ 2 is needed beyond the displayed assumptions. -/
theorem universal_iff_position (hm : n < m) (hu : m ≤ 2 * n) (gap : Gap A) :
    Universal A w ↔ PositionTest A w :=
  universal_iff_position_sparse hm hu gap.sparse

/-! ## An executable test for decidable score comparisons -/

section Checker

variable [DecidableLE α]

private def checkAt (A : Scores α n m) (w : Word n) (i : Fin n) : Bool :=
  match turns m w i with
  | [p] => decide (p < cut n m)
  | [p, q] => decide (cut n m ≤ p ∧
      (i = w (cut n m) ∨ A.a i 0 ≤ A.a i p + A.a i q))
  | _ => false

def positionCheck (A : Scores α n m) (w : Word n) : Bool :=
  (List.finRange n).all (checkAt A w)

omit [Scale α] in
theorem check_iff_position : positionCheck A w = true ↔ PositionTest A w := by
  rw [positionCheck, List.all_eq_true]
  constructor
  · intro h
    constructor
    · intro i
      have hh := h i (List.mem_finRange i)
      unfold checkAt at hh
      split at hh
      · rename_i p he
        exact Or.inl ⟨p, he, of_decide_eq_true hh⟩
      · rename_i p q he
        exact Or.inr ⟨p, q, he, (of_decide_eq_true hh).1⟩
      · contradiction
    · intro i p q he hi
      have hh := h i (List.mem_finRange i)
      simp [checkAt, he, hi] at hh
      exact hh.2
  · intro h i _
    rcases h.1 i with ⟨p, he, hp⟩ | ⟨p, q, he, hp⟩
    · simp [checkAt, he, hp]
    · by_cases hi : i = w (cut n m)
      · unfold checkAt
        rw [he]
        simp [hp, hi]
      · simp [checkAt, he, hp, h.2 i p q he hi]

theorem check_correct_sparse (hm : n < m) (hu : m ≤ 2 * n) (gap : SparseGap A) :
    positionCheck A w = true ↔ Universal A w :=
  check_iff_position.trans (universal_iff_position_sparse hm hu gap).symm

theorem check_correct (hm : n < m) (hu : m ≤ 2 * n) (gap : Gap A) :
    positionCheck A w = true ↔ Universal A w :=
  check_iff_position.trans (universal_iff_position hm hu gap).symm

omit [Scale α] in
theorem check_congr {v : Word n} (A : Scores α n m) (hm : n < m)
    (h : ∀ t, t < m → w t = v t) :
    positionCheck A w = positionCheck A v := by
  have he : checkAt A w = checkAt A v := by
    funext i
    have ht : turns m w i = turns m v i := by
      apply List.filter_congr
      intro t hmem
      rw [h t (List.mem_range.mp hmem)]
    have hb : cut n m < m := by unfold cut; omega
    unfold checkAt
    rw [ht, h _ hb]
  rw [positionCheck, positionCheck, he]

end Checker

/-! ## Three agents and six goods

The first two agents use [100,64,40,30,20,10]. The third uses
[10,9,8,7,6,5]. The universal words will be determined exactly.
-/

namespace Three

private def score (i : Fin 3) (t : Nat) : Nat :=
  if i = 2 then 10 - t else
    if t = 0 then 100 else if t = 1 then 64 else 10 * (6 - t)

def rows : Scores Nat 3 6 where
  a := score
  pos i r hr := by unfold score; repeat' (first | split | omega)
  decr i r s hrs hs := by unfold score; repeat' (first | split | omega)

theorem gap : Gap rows := by
  intro _ i
  change ¬ score i 1 + score i 2 ≤ score i 0
  unfold score
  split <;> decide

def accepted : List (List (Fin 3)) :=
  [[0,1,1,0,2,2], [0,1,1,2,0,2], [0,1,1,2,2,0],
   [1,0,0,1,2,2], [1,0,0,2,1,2], [1,0,0,2,2,1]]

def entries (w : Word 3) := [w 0, w 1, w 2, w 3, w 4, w 5]

def word (a b c d e f : Fin 3) : Word 3
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f

/-- Closed finite check of the positional predicate, using kernel reduction. -/
private theorem table : ∀ a b c d e f : Fin 3,
    positionCheck rows (word a b c d e f) = true ↔ [a,b,c,d,e,f] ∈ accepted := by
  decide +kernel

/-- Six different words, each of length six. -/
theorem six_distinct : accepted.length = 6 ∧ accepted.Nodup ∧
    ∀ v ∈ accepted, v.length = 6 := by
  decide +kernel

theorem classification (w : Word 3) : Universal rows w ↔ entries w ∈ accepted := by
  let v := word (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)
  have hv : ∀ t, t < 6 → w t = v t := by
    intro t ht
    have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [← check_correct (by decide) (by decide) gap,
    check_congr rows (by decide) hv]
  exact table _ _ _ _ _ _

theorem example_universal : Universal rows (word 0 1 1 2 2 0) :=
  (classification _).mpr (by decide)

theorem forced_repeat {w : Word 3} (h : Universal rows w) : w 1 = w 2 := by
  have he := (classification w).mp h
  simp [entries, accepted] at he
  omega

/-- Even the first three turns cannot be a permutation. -/
theorem no_two_rounds {w : Word 3} (h : Universal rows w) :
    ¬ [w 0, w 1, w 2].Nodup := by
  simp [forced_repeat h]

end Three

/-! ## Positive Borda specializations -/

namespace Borda

def rows (n m : Nat) : Scores Nat n m where
  a _ t := m - t
  pos _ _ _ := by omega
  decr _ _ _ _ _ := by omega

theorem gap (hn : 2 ≤ n) : Gap (rows n m) := by
  intro _ _
  unfold rows
  simp only
  omega

/-- In zero-based positions, the Borda bound is p+q ≤ m.
The exception automatically satisfies it whenever the cut is at most one. -/
def PairBound (m : Nat) (w : Word n) : Prop :=
  ∀ i p q, turns m w i = [p, q] → p + q ≤ m

theorem criterion (hn : 2 ≤ n) (hm : n < m) (hu : m ≤ 2 * n) (hc : cut n m ≤ 1) :
    Universal (rows n m) w ↔ Form m w ∧ PairBound m w := by
  rw [universal_iff_position hm hu (gap hn)]
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro i p q hp
    obtain ⟨hpq, hq, _, _⟩ := first_two hp
    by_cases hi : i = w (cut n m)
    · obtain ⟨u, he⟩ := h.1.first_double hm
      rw [hi, he] at hp
      have : cut n m = p ∧ u = q := by simpa using hp
      omega
    · have he := h.2 i p q hp hi
      change m - 0 ≤ (m - p) + (m - q) at he
      omega
  · rintro ⟨hf, hb⟩
    refine ⟨hf, ?_⟩
    intro i p q hp _
    have := hb i p q hp
    change m - 0 ≤ (m - p) + (m - q)
    omega

/-- At length 2n, an occurrence in each half and the label bound.
The one-based label of the agent in zero-based slot q is 2n−q.
Its first position p+1 must be at most this label plus one. -/
def EvenForm (w : Word n) : Prop :=
  ∀ i, ∃ p q, turns (2*n) w i = [p, q] ∧ p < n ∧ n ≤ q ∧ p ≤ 2*n - q

private theorem even_pairs (hf : Form (2*n) w) (hb : PairBound (2*n) w) (i : Fin n) :
    ∃ p q, turns (2*n) w i = [p, q] ∧ p < n ∧ p + q ≤ 2*n := by
  rcases hf i with ⟨t, _, ht⟩ | ⟨p, q, hp, _⟩
  · simp [cut] at ht
  · have hpq := (first_two hp).1
    have bound := hb i p q hp
    exact ⟨p, q, hp, by omega, bound⟩

theorem even (hn : 2 ≤ n) (w : Word n) : Universal (rows n (2*n)) w ↔ EvenForm w := by
  rw [criterion hn (by omega) (by omega) (by simp [cut])]
  constructor
  · rintro ⟨hf, hb⟩
    have hpos : ∀ i, 1 ≤ (turns n w i).length := by
      intro i
      obtain ⟨p, _, hp, hpn, _⟩ := even_pairs hf hb i
      exact List.length_pos_of_mem (mem_turns.mpr ⟨hpn, (first_two hp).2.2.1⟩)
    intro i
    have hupper := quota_extra 1 hpos i
    have hone : (turns n w i).length = 1 := by have := hpos i; omega
    obtain ⟨u, hu⟩ := List.length_eq_one_iff.mp hone
    obtain ⟨p, q, hp, hpn, hsum⟩ := even_pairs hf hb i
    obtain ⟨hpq, _, wp, wq⟩ := first_two hp
    refine ⟨p, q, hp, hpn, ?_, by omega⟩
    apply Nat.le_of_not_gt
    intro hqn
    have h₁ : p ∈ turns n w i := mem_turns.mpr ⟨hpn, wp⟩
    have h₂ : q ∈ turns n w i := mem_turns.mpr ⟨hqn, wq⟩
    simp [hu] at h₁ h₂
    omega
  · intro h
    constructor
    · intro i
      obtain ⟨p, q, hp, _⟩ := h i
      exact Or.inr ⟨p, q, hp, by simp [cut]⟩
    · intro i p q hp
      obtain ⟨u, v, hu, _, _, he⟩ := h i
      have hq := (first_two hp).2.1
      rw [hp] at hu
      have : p = u ∧ q = v := by simpa using hu
      omega

/-- For the odd case, summing the actual turn numbers over agents. -/
private theorem total_indices (m : Nat) (w : Word n) :
    ((List.finRange n).map (fun i => (turns m w i).sum)).sum = (List.range m).sum := by
  induction m with
  | zero => simp [turns, sum_const]
  | succ m ih =>
    have e : (fun i => (turns (m+1) w i).sum) =
        (fun i => (turns m w i).sum + if w m = i then m else 0) := by
      funext i
      by_cases h : w m = i <;> simp [turns, List.range_succ, h]
    rw [e, sum_map_add _ (fun i => (turns m w i).sum)
      (fun i => if w m = i then m else 0), ih,
      one_hot _ (List.nodup_finRange n)]
    simp [List.range_succ]

private theorem sum_range (m : Nat) : 2 * (List.range m).sum + m = m * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.sum_append, Nat.mul_succ (m+1) m, Nat.succ_mul m m]
    simp only [List.sum_cons, List.sum_nil]
    omega

private theorem sum_attains (xs : List (Fin n)) (f : Fin n → Nat) (k : Nat)
    (h : ∀ i, f i ≤ k) (he : (xs.map f).sum = xs.length * k) :
    ∀ i ∈ xs, f i = k := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at he
    have hle := sum_le xs f k h
    have hi := h i
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · omega
    · exact ih (by omega) j hj

/-- At length 2n−1 the initial agent never returns. Every other agent
appears in two mirror positions of the remaining word. -/
def OddForm (w : Word n) : Prop :=
  turns (2*n-1) w (w 0) = [0] ∧
    ∀ i, i ≠ w 0 → ∃ p q, turns (2*n-1) w i = [p, q] ∧ p + q = 2*n-1

private theorem odd_shape (hm : n < m) (hc : cut n m = 1) (hf : Form m w) :
    turns m w (w 0) = [0] ∧ ∀ i, i ≠ w 0 → ∃ p q, turns m w i = [p, q] := by
  constructor
  · have hmem : 0 ∈ turns m w (w 0) := mem_turns.mpr ⟨by omega, rfl⟩
    rcases hf (w 0) with ⟨t, ht, _⟩ | ⟨p, q, hp, hge⟩
    · simp [ht] at hmem
      rw [ht, hmem]
    · have := (first_two hp).1
      simp [hp] at hmem
      omega
  · intro i hi
    rcases hf i with ⟨t, ht, hlt⟩ | ⟨p, q, hp, _⟩
    · have e : t = 0 := by omega
      exact False.elim (hi ((singleton_turn ht).2.symm.trans (congrArg w e)))
    · exact ⟨p, q, hp⟩

/-- Give the singleton an extra m units. There are n contributions bounded
by m with total n*m, so every one reaches its cap. -/
private theorem odd_equalities (hm : n < m) (he : m + 1 = 2*n)
    (hf : Form m w) (hb : PairBound m w) :
    turns m w (w 0) = [0] ∧
    ∀ i, i ≠ w 0 → ∃ p q, turns m w i = [p, q] ∧ p + q = m := by
  have hc : cut n m = 1 := by unfold cut; omega
  obtain ⟨h0, hpairs⟩ := odd_shape hm hc hf
  let f := fun i => (turns m w i).sum + if w 0 = i then m else 0
  have hle : ∀ i, f i ≤ m := by
    intro i
    by_cases hi : w 0 = i
    · rw [← hi]
      simp [f, h0]
    · obtain ⟨p, q, hp⟩ := hpairs i (Ne.symm hi)
      simpa [f, hp, hi] using hb i p q hp
  have hsum : ((List.finRange n).map f).sum = (List.finRange n).length * m := by
    unfold f
    rw [sum_map_add _ (fun i => (turns m w i).sum)
      (fun i => if w 0 = i then m else 0), total_indices,
      one_hot _ (List.nodup_finRange n), List.length_finRange]
    simp only [List.mem_finRange, ite_true]
    have hsum := sum_range m
    have hprod : m*m + m = 2*(n*m) := by
      rw [← Nat.succ_mul, show m.succ = 2*n from he, Nat.mul_assoc]
    omega
  refine ⟨h0, ?_⟩
  intro i hi
  obtain ⟨p, q, hp⟩ := hpairs i hi
  have hh := sum_attains _ f m hle hsum i (List.mem_finRange _)
  exact ⟨p, q, hp, by simpa [f, hp, Ne.symm hi] using hh⟩

theorem odd (hn : 2 ≤ n) (w : Word n) : Universal (rows n (2*n-1)) w ↔ OddForm w := by
  rw [criterion hn (by omega) (by omega) (by unfold cut; omega)]
  constructor
  · exact fun h => odd_equalities (by omega) (by omega) h.1 h.2
  · rintro ⟨h0, hpairs⟩
    constructor
    · intro i
      by_cases hi : i = w 0
      · exact Or.inl ⟨0, hi.symm ▸ h0, by unfold cut; omega⟩
      · obtain ⟨p, q, hp, he⟩ := hpairs i hi
        have hq := (first_two hp).2.1
        exact Or.inr ⟨p, q, hp, by unfold cut; omega⟩
    · intro i p q hp
      by_cases hi : i = w 0
      · rw [hi, h0] at hp
        simp at hp
      · obtain ⟨u, v, hu, he⟩ := hpairs i hi
        rw [hp] at hu
        have : p = u ∧ q = v := by simpa using hu
        omega

end Borda

/-! ## Sharpness of the exception allowance

The first s+1 agents have geometric rows and pick once. All later
agents have flat enough rows for any two goods to cover any one good.
The final agent picks three times. -/

namespace Sharp

private def steep (m t : Nat) := 3 ^ (m-1-t)

private theorem steep_step (hpq : p < q) (hq : q < m) :
    3 * steep m q ≤ steep m p := by
  unfold steep
  rw [Nat.mul_comm, ← Nat.pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem steep_pos (m t : Nat) : 0 < steep m t :=
  Nat.pow_pos (by decide)

def rows (n m : Nat) : Scores Nat n m where
  a i t := if i.val < cut n m + 1 then steep m t else 2*m - t
  pos i t ht := by
    have := steep_pos m t
    split <;> omega
  decr i p q hpq hq := by
    have := steep_step hpq hq
    have := steep_pos m q
    split <;> omega

theorem failures (hm : n+2 ≤ m) (hu : m ≤ 2*n) (i : Fin n) :
    (rows n m).a i 1 + (rows n m).a i 2 ≤ (rows n m).a i 0 ↔
    i.val < cut n m + 1 := by
  have h1 := steep_step (show 0 < 1 by decide) (show 1 < m by omega)
  have h2 := steep_step (show 0 < 2 by decide) (show 2 < m by omega)
  unfold rows
  simp only
  split <;> omega

/-- The last three turns go to label n−1. Values of the word after m are unused. -/
def word (hm : n+2 ≤ m) (hu : m ≤ 2*n) : Word n := fun t =>
  ⟨if t < cut n m + 1 then t else min (n-1) ((t + (cut n m + 1)) / 2),
    by unfold cut; split <;> omega⟩

private theorem sorted_ext {xs ys : List Nat}
    (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·))
    (h : ∀ t, t ∈ xs ↔ t ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    symm
    exact List.eq_nil_iff_forall_not_mem.mpr (fun t ht => by simpa using (h t).mpr ht)
  | cons x xs ih =>
    cases ys with
    | nil => have := h x; simp at this
    | cons y ys =>
      obtain ⟨hx, hx'⟩ := List.pairwise_cons.mp hx
      obtain ⟨hy, hy'⟩ := List.pairwise_cons.mp hy
      have hxy : x = y := by
        by_cases he : x = y
        · exact he
        · have h1 : x ∈ ys := (List.mem_cons.mp ((h x).mp (by simp))).resolve_left he
          have h2 : y ∈ xs := (List.mem_cons.mp ((h y).mpr (by simp))).resolve_left (Ne.symm he)
          have := hx y h2
          have := hy x h1
          omega
      subst y
      apply congrArg (List.cons x)
      apply ih hx' hy'
      intro t
      by_cases e : t = x
      · subst t
        have hn : x ∉ xs := fun hmem => Nat.lt_irrefl _ (hx _ hmem)
        have hn' : x ∉ ys := fun hmem => Nat.lt_irrefl _ (hy _ hmem)
        simp [hn, hn']
      · simpa [e] using h t

variable (hm : n+2 ≤ m) (hu : m ≤ 2*n)

private theorem early (i : Fin n) (hi : i.val < cut n m + 1) :
    turns m (word hm hu) i = [i.val] := by
  apply sorted_ext (turns_ordered _ _ _) (by simp)
  intro t
  simp only [mem_turns, word, Fin.ext_iff, List.mem_singleton]
  unfold cut at *
  split <;> omega

private theorem pair (i : Fin n) (hi : cut n m + 1 ≤ i.val) (hn : i.val < n-1) :
    turns m (word hm hu) i = [2*i.val-(cut n m+1), 2*i.val-(cut n m+1)+1] := by
  apply sorted_ext (turns_ordered _ _ _) (by simp)
  intro t
  simp [word, Fin.ext_iff]
  unfold cut at *
  split <;> omega

private theorem last (i : Fin n) (hi : i.val = n-1) :
    turns m (word hm hu) i = [m-3,m-2,m-1] := by
  apply sorted_ext (turns_ordered _ _ _) (by simp; omega)
  intro t
  simp [word, Fin.ext_iff]
  unfold cut at *
  split <;> omega

/-- Every observer covers any single good taken after the initial block. -/
private theorem covers_one (hr : Admissible (word hm hu) i r)
    (ht : cut n m + 1 ≤ t) (htm : t < m) :
    (rows n m).a i (r t) ≤ value ((rows n m).a i) r (turns m (word hm hu) i) := by
  by_cases hi : i.val < cut n m + 1
  · have he := early hm hu i hi
    have hw := (singleton_turn he).2
    rw [he, value_one]
    exact (rows n m).antitone i (hr _ hw t (by omega) htm) (r.lt htm)
  · have long : ∀ p q xs, turns m (word hm hu) i = p :: q :: xs →
        (rows n m).a i (r t) ≤ value ((rows n m).a i) r (turns m (word hm hu) i) := by
      intro p q xs he
      obtain ⟨hpq, hq, _, _⟩ := first_two he
      have hpr := r.lt (show p < m by omega)
      have hqr := r.lt hq
      rw [he, value_cons, value_cons]
      have hs : ∀ u, (rows n m).a i u = 2*m - u := fun u => by simp [rows, hi]
      rw [hs, hs, hs]
      omega
    by_cases hj : i.val < n-1
    · exact long _ _ _ (pair hm hu i (by omega) hj)
    · exact long _ _ _ (last hm hu i (by omega))

/-- Every other observer covers two goods from the final triple.
A geometric row makes each later good worth at most a third of the pick.
A two-pick agent has two earlier opportunities to choose them. -/
private theorem covers_two (hr : Admissible (word hm hu) i r)
    (hn : i.val < n-1) {t u : Nat}
    (ht : m-3 ≤ t) (htm : t < m) (hu' : m-3 ≤ u) (hum : u < m) :
    (rows n m).a i (r t) + (rows n m).a i (r u) ≤
      value ((rows n m).a i) r (turns m (word hm hu) i) := by
  by_cases hi : i.val < cut n m + 1
  · have he := early hm hu i hi
    have hw := (singleton_turn he).2
    have hbefore : i.val < m-3 := by unfold cut at hi; omega
    have small : ∀ v, m-3 ≤ v → v < m → 3 * steep m (r v) ≤ steep m (r i.val) := by
      intro v hv hv'
      have heq := hr _ hw v (by omega) hv'
      have hne : r i.val ≠ r v := fun e => (show i.val ≠ v by omega) (r.inj e)
      exact steep_step (by omega) (r.lt hv')
    have := small t ht htm
    have := small u hu' hum
    rw [he, value_one]
    simp only [rows, hi, ite_true]
    omega
  · have he := pair hm hu i (by omega) hn
    obtain ⟨_, _, wp, wq⟩ := first_two he
    rw [he, value_two]
    apply Nat.add_le_add
    · exact (rows n m).antitone i (hr _ wp t (by unfold cut; omega) htm) (r.lt htm)
    · exact (rows n m).antitone i (hr _ wq u (by unfold cut; omega) hum) (r.lt hum)

theorem sound : Universal (rows n m) (word hm hu) := by
  apply universal_iff_observer.mpr
  intro i r hr j hij t ht
  by_cases hj : j.val < cut n m + 1
  · rw [early hm hu j hj] at ht ⊢
    rw [List.mem_singleton.mp ht, List.erase_cons_head, value_nil]
    exact Nat.zero_le _
  by_cases hlast : j.val = n-1
  · have hne : i.val ≠ j.val := fun e => hij (Fin.ext e)
    have hsmall : i.val < n-1 := by omega
    rw [last hm hu j hlast] at ht ⊢
    have hmem : t = m-3 ∨ t = m-2 ∨ t = m-1 := by simpa using ht
    rcases hmem with rfl | rfl | rfl
    · rw [List.erase_cons_head, value_two]
      exact covers_two hm hu hr hsmall (by omega) (by omega) (by omega) (by omega)
    · rw [List.erase_cons_tail (by simp; omega), List.erase_cons_head, value_two]
      exact covers_two hm hu hr hsmall (by omega) (by omega) (by omega) (by omega)
    · rw [List.erase_cons_tail (by simp; omega), List.erase_cons_tail (by simp; omega),
        List.erase_cons_head, value_two]
      exact covers_two hm hu hr hsmall (by omega) (by omega) (by omega) (by omega)
  · have he := pair hm hu j (by omega) (by omega)
    have hbound := (first_two he).2.1
    rw [he] at ht ⊢
    simp at ht
    rcases ht with rfl | rfl
    · rw [List.erase_cons_head, value_one]
      exact covers_one hm hu hr (by omega) (by omega)
    · rw [List.erase_cons_tail (by simp), List.erase_cons_head, value_one]
      exact covers_one hm hu hr (by omega) (by omega)

/-- With just one additional failing label, the equivalence can fail for
every permitted size n+2 ≤ m ≤ 2n. The last agent takes three turns. -/
theorem sharpness (hm : n+2 ≤ m) (hu : m ≤ 2*n) :
    ∃ (A : Scores Nat n m) (w : Word n),
      (∀ i, A.a i 1 + A.a i 2 ≤ A.a i 0 ↔ i.val < cut n m + 1) ∧
      Universal A w ∧ ¬ PositionTest A w ∧
      ∃ j, turns m w j = [m-3, m-2, m-1] := by
  let j : Fin n := ⟨n-1, by omega⟩
  have hj := last hm hu j rfl
  refine ⟨rows n m, word hm hu, failures hm hu, sound hm hu, ?_, j, hj⟩
  intro h
  rcases h.1 j with ⟨_, he, _⟩ | ⟨_, _, he, _⟩ <;> rw [hj] at he <;> simp at he

end Sharp

#print axioms run_exists
#print axioms run_unique
#print axioms sincere_score_bound
#print axioms universal_iff_observer
#print axioms universal_iff_position_sparse
#print axioms universal_iff_position
#print axioms Form.counts
#print axioms check_correct_sparse
#print axioms check_correct
#print axioms Three.classification
#print axioms Three.no_two_rounds
#print axioms Borda.even
#print axioms Borda.odd
#print axioms Sharp.sharpness

end FairDraft
