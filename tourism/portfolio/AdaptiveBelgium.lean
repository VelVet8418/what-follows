import Ardennes

/-!
Deterministic adaptive queries for BE34, 2021 to 2022. The only answer
needed in each month is the foreign count. The domestic count is its
complement in the known monthly total. All witness rows are hypothetical.
-/
namespace Ardennes.Adaptive

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- At most n questions. Stopping early and asking a month twice are allowed. -/
inductive Plan : Nat → Type where
  | done {n : Nat} (answer : Bool) : Plan n
  | ask {n : Nat} (i : Month) (next : Nat → Plan n) : Plan (n + 1)

def Plan.run {n : Nat} (p : Plan n) (f : Row) : Bool :=
  match p with
  | .done answer => answer
  | .ask m next => (next (f m)).run f

/-- Ordered list of all questions and the observed answers. -/
def Plan.trace {n : Nat} (p : Plan n) (f : Row) : List (Month × Nat) :=
  match p with
  | .done _ => []
  | .ask m next => (m, f m) :: (next (f m)).trace f

def Indistinguishable {n : Nat} (p : Plan n) (f g : Row) :=
  p.trace f = p.trace g ∧ p.run f = p.run g

def Correct {n : Nat} (p : Plan n) : Prop :=
  ∀ f, Matches f → (p.run f = true ↔ Both f)

/-! Accounting for single entries and for a one-night transfer. -/
private def put (f : Row) (a : Month) (v : Nat) : Row :=
  fun i => if i = a then v else f i

private theorem balanceAux {n : Nat} (f : Fin n → Nat) (a : Fin n) (v : Nat) :
    (List.ofFn (fun i => if i = a then v else f i)).sum + f a =
    (List.ofFn f).sum + v := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    cases a using Fin.cases with
    | zero =>
      simp [List.ofFn_succ, Fin.succ_ne_zero]
      omega
    | succ a =>
      have tail := ih (fun i => f i.succ) a
      simp [List.ofFn_succ, Ne.symm (Fin.succ_ne_zero a)]
      omega

private theorem balance (f : Row) (a : Month) (v : Nat) :
    annual (put f a v) + f a = annual f + v := balanceAux f a v

private theorem sumAdd {n : Nat} (f g : Fin n → Nat) :
    (List.ofFn (fun i => f i + g i)).sum = (List.ofFn f).sum + (List.ofFn g).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ, List.sum_cons]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    omega

def shift (f : Row) (a b : Month) := put (put f a (f a + 1)) b (f b - 1)

theorem shift_valid (f : Row) (a b : Month) (hm : Matches f) (hab : a ≠ b)
    (room : f a < combined a) (stock : 0 < f b) : Matches (shift f a b) := by
  let g := shift f a b
  have bound (i) : g i ≤ combined i := by
    have hi := hm.1 i
    by_cases ia : i = a
    · subst i
      simp [g, shift, put, hab]
      omega
    by_cases ib : i = b
    · subst i
      simp [g, shift, put]
      omega
    simp [g, shift, put, ia, ib]
    omega
  have col (i) : dom g i + g i = combined i := Nat.sub_add_cancel (bound i)
  have count : annual g = 1193169 := by
    have p := balance f a (f a + 1)
    have q := balance (put f a (f a + 1)) b (f b - 1)
    rw [show put f a (f a + 1) b = f b by simp [put, Ne.symm hab]] at q
    change annual g + _ = _ at q
    have := hm.2.2
    omega
  have eq := congrArg annual (funext col)
  unfold annual at eq
  rw [sumAdd (dom g) g] at eq
  change annual (dom g) + annual g = annual combined at eq
  have hc : annual combined = 3200491 := reported.2.2.2.2.1
  exact ⟨col, by change annual (dom g) = 2007322; omega, count⟩

/-! h and l are the high and low summer months. c is the low spring month
and d the other spring month. j is a second foreign peak chosen at the end. -/
abbrev Pair (s t a b : Month) := (a = s ∧ b = t) ∨ (a = t ∧ b = s)
abbrev Summer (h l : Month) := Pair july august h l
abbrev Spring (c d : Month) := Pair april may c d

def reply (h l c : Month) : Row := fun i =>
  if i = h then 549303 else if i = l ∨ i = c then 17933 else 66000

def base (h l c j : Month) := put (reply h l c) j 80000

abbrev Free (h l c j : Month) := j ≠ h ∧ j ≠ l ∧ j ≠ c

/-- Nine choices of j for each of the four orderings. -/
theorem profiles {h l c d : Month} (hs : Summer h l) (hp : Spring c d) :
    ∀ j : Month, Free h l c j →
      let f := base h l c j
      Matches f ∧ (∀ i, 0 < f i ∧ f i < combined i) ∧
      l ≠ c ∧ l ≠ h ∧ c ≠ h ∧ 791647 ≤ dom f l + dom f c ∧
      f h = 549303 ∧ f j = 80000 ∧ (∀ i, i ≠ h → f i ≤ 80000) := by
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Move one foreign night to either foreign peak, from a nonpeak.
The domestic pair l,c can only gain nights. -/
theorem opposite {h l c d j a b : Month} (hs : Summer h l) (hp : Spring c d)
    (hj : Free h l c j) (toPeak : a = h ∨ a = j) (bh : b ≠ h) (bj : b ≠ j) :
    let f := base h l c j
    let g := shift f a b
    Matches f ∧ Matches g ∧ ¬ Both f ∧ Both g := by
  let f := base h l c j
  let g := shift f a b
  obtain ⟨mf, bound, lc, lh, ch, hit, high, second, others⟩ := profiles hs hp j hj
  have ab : a ≠ b := by rcases toPeak with rfl | rfl <;> exact Ne.symm (by assumption)
  have mg := shift_valid f a b mf ab (bound a).2 (bound b).1
  have no : ¬ Both f := by
    rintro ⟨_, i, k, ik, pass⟩
    change f h = 549303 at high
    by_cases ih : i = h
    · subst i
      have h₁ : f k ≤ 80000 := others k (Ne.symm ik)
      omega
    by_cases kh : k = h
    · subst k
      have h₁ : f i ≤ 80000 := others i ih
      omega
    have h₁ : f i ≤ 80000 := others i ih
    have h₂ : f k ≤ 80000 := others k kh
    omega
  have safe (m : Month) (ma : m ≠ a) : dom f m ≤ dom g m := by
    have le : g m ≤ f m := by
      by_cases mb : m = b <;> simp [g, shift, put, ma, mb]
    exact Nat.sub_le_sub_left le _
  have la : l ≠ a := by rcases toPeak with rfl | rfl; exact lh; exact Ne.symm hj.2.1
  have ca : c ≠ a := by rcases toPeak with rfl | rfl; exact ch; exact Ne.symm hj.2.2
  have hit' : 791647 ≤ dom g l + dom g c :=
    Nat.le_trans hit (Nat.add_le_add (safe l la) (safe c ca))
  have peak : g h + g j = 629304 := by
    change f h = 549303 at high
    change f j = 80000 at second
    rcases toPeak with rfl | rfl <;>
      simp [g, shift, put, Ne.symm bh, Ne.symm bj, hj.1, Ne.symm hj.1, high, second]
  exact ⟨mf, mg, no, ⟨l, c, lc, hit'⟩, ⟨h, j, Ne.symm hj.1, Nat.le_of_eq peak.symm⟩⟩

/-! For each pair, choose the first element when the first question
from that pair arrives. Previously supplied answers must stay unchanged. -/

def Ordered (q : List Month) (a b : Month) := b ∈ q → a ∈ q

def Ready (q : List Month) (h l c d : Month) :=
  Summer h l ∧ Spring c d ∧ Ordered q h l ∧ Ordered q c d

private theorem order_pair {x y a b : Month} {q : List Month}
    (hp : Pair x y a b) (ho : Ordered q a b) (m : Month) :
    ∃ u v, Pair x y u v ∧ Ordered q u v ∧ Ordered (m :: q) u v ∧
      ∀ i, i ∈ q → (i = u ↔ i = a) ∧ (i = v ↔ i = b) := by
  by_cases ok : Ordered (m :: q) a b
  · exact ⟨a, b, hp, ho, ok, by simp⟩
  have na : a ∉ q := fun ha => ok fun _ => List.mem_cons_of_mem _ ha
  have nb : b ∉ q := fun hb => na (ho hb)
  have mb : m = b := by
    by_cases e : m = b
    · exact e
    apply False.elim
    apply ok
    intro hb
    exact False.elim ((List.mem_cons.mp hb).elim (Ne.symm e) nb)
  have flip : Pair x y b a := by
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
  refine ⟨b, a, flip, fun ha => False.elim (na ha), fun _ => by simp [mb], ?_⟩
  intro i hi
  have ia : i ≠ a := fun eq => na (eq ▸ hi)
  have ib : i ≠ b := fun eq => nb (eq ▸ hi)
  simp [ia, ib]

theorem update {q : List Month} {h l c d : Month} (ready : Ready q h l c d) (m : Month) :
    ∃ u v w z, Ready q u v w z ∧ Ready (m :: q) u v w z ∧
      ∀ i, i ∈ q → reply u v w i = reply h l c i := by
  obtain ⟨hs, hp, os, op⟩ := ready
  obtain ⟨u, v, summer, e, e', s₁⟩ := order_pair hs os m
  obtain ⟨w, z, spring, f, f', s₂⟩ := order_pair hp op m
  refine ⟨u, v, w, z, ⟨summer, spring, e, f⟩, ⟨summer, spring, e', f'⟩, ?_⟩
  intro i hi
  simp [reply, (s₁ i hi).1, (s₁ i hi).2, (s₂ i hi).1]

private theorem missing (q : List Month) (h : q.length < 12) : ∃ j, j ∉ q := by
  apply Classical.byContradiction
  intro none
  have sub : List.finRange 12 ⊆ q := by
    intro i _
    exact Classical.byContradiction fun hn => none ⟨i, hn⟩
  have len := (List.nodup_finRange 12).length_le_of_subset sub
  rw [List.length_finRange] at len
  omega

private theorem free_spring {h l c d : Month} (hs : Summer h l) (hp : Spring c d) :
    Free h l c d := by
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- q consists of earlier questions, m is the final question. Pick j and
the two hidden transfer endpoints. If both summer months remain hidden,
j may be m itself. This is why the final reply may differ from reply. -/
theorem choose {q : List Month} {m h l c d : Month} (count : q.length ≤ 9)
    (old : Ready q h l c d) (new : Ready (m :: q) h l c d) :
    ∃ j a b, Free h l c j ∧ j ∉ q ∧ a ∉ m :: q ∧ b ∉ m :: q ∧
      (a = h ∨ a = j) ∧ b ≠ h ∧ b ≠ j := by
  have dh := free_spring old.1 old.2.1
  have lh : l ≠ h := by
    rcases old.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  by_cases seen : h ∈ m :: q
  · have pick : ∃ j, Free h l c j ∧ j ∉ m :: q := by
      by_cases hc : c ∈ m :: q
      · obtain ⟨j, hj⟩ := missing (l :: m :: q) (by simp; omega)
        obtain ⟨jl, out⟩ := not_or.mp (mt List.mem_cons.mpr hj)
        exact ⟨j, ⟨fun eq => out (eq.symm ▸ seen), jl, fun eq => out (eq.symm ▸ hc)⟩, out⟩
      · exact ⟨d, dh, fun hd => hc (new.2.2.2 hd)⟩
    obtain ⟨j, free, out⟩ := pick
    obtain ⟨b, hb⟩ := missing (j :: m :: q) (by simp; omega)
    obtain ⟨bj, hole⟩ := not_or.mp (mt List.mem_cons.mpr hb)
    exact ⟨j, j, b, free, fun hj => out (List.mem_cons_of_mem _ hj), out, hole,
           .inr rfl, fun eq => hole (eq.symm ▸ seen), bj⟩
  · have lowOut : l ∉ m :: q := fun hl => seen (new.2.2.1 hl)
    have pick : ∃ j, Free h l c j ∧ j ∉ q := by
      by_cases hc : c ∈ q
      · obtain ⟨j, hj⟩ := missing (h :: l :: q) (by simp; omega)
        simp only [List.mem_cons, not_or] at hj
        exact ⟨j, ⟨hj.1, hj.2.1, fun eq => hj.2.2 (eq.symm ▸ hc)⟩, hj.2.2⟩
      · exact ⟨d, dh, fun hd => hc (old.2.2.2 hd)⟩
    obtain ⟨j, free, out⟩ := pick
    exact ⟨j, h, l, free, out, seen, lowOut, .inl rfl, lh, Ne.symm free.2.1⟩

def Twin (q : List Month) (r f g : Row) :=
  Matches f ∧ Matches g ∧ ¬ Both f ∧ Both g ∧ ∀ i, i ∈ q → f i = r i ∧ g i = r i

/-- Supply a common answer to the last question with opposite feasible verdicts. -/
theorem finish {q : List Month} {h l c d : Month}
    (ready : Ready q h l c d) (count : q.length ≤ 9) (m : Month) :
    ∃ f g, Twin q (reply h l c) f g ∧ f m = g m := by
  obtain ⟨u, v, w, z, old, new, agree⟩ := update ready m
  obtain ⟨j, a, b, free, hj, ha, hb, peak, bh, bj⟩ := choose count old new
  let f := base u v w j
  let g := shift f a b
  obtain ⟨mf, mg, no, yes⟩ := opposite old.1 old.2.1 free peak bh bj
  have same (i) (hi : i ∈ m :: q) : f i = g i := by
    have ia : i ≠ a := fun eq => ha (eq ▸ hi)
    have ib : i ≠ b := fun eq => hb (eq ▸ hi)
    simp [g, shift, put, ia, ib]
  refine ⟨f, g, ⟨mf, mg, no, yes, ?_⟩, same m (List.mem_cons_self ..)⟩
  intro i hi
  have ij : i ≠ j := fun eq => hj (eq ▸ hi)
  rw [← same i (List.mem_cons_of_mem _ hi), ← agree i hi]
  simp [f, base, put, ij]

private theorem constant (p : Plan 0) (f g : Row) : Indistinguishable p f g := by
  cases p
  exact ⟨rfl, rfl⟩

/-- The first nine replies are consistent with a high summer count and two low counts.
For the last question the construction may also disclose the second peak. -/
theorem adversary {n : Nat} (p : Plan n) (q : List Month) (h l c d : Month)
    (ready : Ready q h l c d) (prior : q.length ≤ 9) (budget : q.length + n ≤ 10) :
    ∃ f g, Twin q (reply h l c) f g ∧ Indistinguishable p f g := by
  induction p generalizing q h l c d with
  | done answer =>
    obtain ⟨f, g, ok, _⟩ := finish ready prior july
    exact ⟨f, g, ok, rfl, rfl⟩
  | @ask n m next ih =>
    cases n with
    | zero =>
      obtain ⟨f, g, ok, same⟩ := finish ready prior m
      refine ⟨f, g, ok, ?_⟩
      simp only [Indistinguishable, Plan.run, Plan.trace, same]
      have eq := constant (next (g m)) f g
      exact ⟨congrArg (List.cons _) eq.1, eq.2⟩
    | succ n =>
      obtain ⟨u, v, w, z, _, new, agree⟩ := update ready m
      let r := reply u v w m
      obtain ⟨f, g, ⟨mf, mg, no, yes, ans⟩, same⟩ :=
        ih r (m :: q) u v w z new (by simp; omega) (by simp; omega)
      refine ⟨f, g, ⟨mf, mg, no, yes, ?_⟩, ?_⟩
      · intro i hi
        rw [← agree i hi]
        exact ans i (List.mem_cons_of_mem _ hi)
      · obtain ⟨ef, eg⟩ := ans m (List.mem_cons_self ..)
        simp only [Indistinguishable, Plan.run, Plan.trace, ef, eg]
        exact ⟨congrArg (List.cons _) same.1, same.2⟩

/-- Explicit statement about the complete transcript, starting with no replies. -/
theorem opposite_transcript {n : Nat} (p : Plan n) (hn : n ≤ 10) :
    ∃ f g, Matches f ∧ Matches g ∧ ¬ Both f ∧ Both g ∧
      p.trace f = p.trace g ∧ p.run f = p.run g := by
  have start : Ready [] july august april may :=
    ⟨.inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩, by simp [Ordered], by simp [Ordered]⟩
  obtain ⟨f, g, ⟨mf, mg, no, yes, _⟩, eq⟩ :=
    adversary p [] _ _ _ _ start (by decide) (by simpa using hn)
  exact ⟨f, g, mf, mg, no, yes, eq⟩

theorem ten_impossible {n : Nat} (p : Plan n) (hn : n ≤ 10) : ¬ Correct p := by
  obtain ⟨f, g, mf, mg, no, yes, _, eq⟩ := opposite_transcript p hn
  intro correct
  apply no
  apply (correct f mf).1
  rw [eq]
  exact (correct g mg).2 yes

/-! Upper bound. Query January through November and reconstruct December. -/
def fixed (q : List Month) (rule : Row → Bool) : Plan q.length :=
  match q with
  | [] => .done (rule (fun _ => 0))
  | i :: rest => .ask i (fun v => fixed rest (fun f => rule (put f i v)))

private theorem run_fixed (q : List Month) (rule : Row → Bool) (f : Row) :
    (fixed q rule).run f = rule (fun i => if i ∈ q then f i else 0) := by
  induction q generalizing rule with
  | nil => simp [fixed, Plan.run]
  | cons i q ih =>
    simp only [fixed, Plan.run, ih]
    apply congrArg rule
    funext j
    by_cases h : j = i <;> simp [put, h]

def firstEleven : List Month := [0,1,2,3,4,5,6,7,8,9,10]

def verdict (padded : Row) := decide (Both (put padded 11 (1193169 - annual padded)))

def eleven : Plan 11 := fixed firstEleven verdict

theorem eleven_correct : Correct eleven := by
  intro f hm
  have mask : (fun i => if i ∈ firstEleven then f i else 0) = put f 11 0 := by
    have mem : ∀ i : Month, i ∈ firstEleven ↔ i ≠ 11 := by decide
    funext i
    by_cases h : i = 11 <;> simp [mem, put, h]
  have total : 1193169 - annual (put f 11 0) = f 11 := by
    have := balance f 11 0
    have := hm.2.2
    omega
  have restore : put (put f 11 0) 11 (f 11) = f := by
    funext i
    by_cases h : i = 11 <;> simp [put, h]
  have run : eleven.run f = verdict (fun i => if i ∈ firstEleven then f i else 0) :=
    run_fixed firstEleven verdict f
  rw [run, mask, verdict, decide_eq_true_iff, total, restore]

theorem optimal :
    Correct eleven ∧ ∀ n : Nat, (∃ p : Plan n, Correct p) → 11 ≤ n := by
  refine ⟨eleven_correct, ?_⟩
  rintro n ⟨p, ok⟩
  exact Nat.le_of_not_gt fun h => ten_impossible p (by omega) ok

#print axioms shift_valid
#print axioms profiles
#print axioms opposite
#print axioms update
#print axioms choose
#print axioms finish
#print axioms adversary
#print axioms opposite_transcript
#print axioms ten_impossible
#print axioms eleven_correct
#print axioms optimal

end Ardennes.Adaptive
