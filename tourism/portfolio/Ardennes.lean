import Std

/-!
Province of Luxembourg (BE34), 2021 to 2022. Counts are guest-nights.
The inputs are transcribed from the EU27 extract. All hypothetical rows use
nonnegative integers. Months have indices 0 (January) through 11 (December).
-/
namespace Ardennes

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

abbrev Month := Fin 12
abbrev Row := Month → Nat
def april : Month := 3
def may : Month := 4
def july : Month := 6
def august : Month := 7

def annual (x : Row) := (List.ofFn x).sum

/-- Any two distinct months may witness a rise. -/
abbrev Pass (x : Row) (target : Nat) :=
  ∃ i j : Month, i ≠ j ∧ target ≤ x i + x j

abbrev Peak (x : Row) (p : Nat) :=
  Pass x p ∧ ∀ i j : Month, i ≠ j → x i + x j ≤ p

def oldD : Row := fun m =>
  [28901,64251,63999,156830,144584,170562,420433,360249,165854,142674,144932,116250][m.val]'m.isLt
def oldF : Row := fun m =>
  [1857,4037,4967,7075,12133,30630,93260,190130,58218,77324,25588,32093][m.val]'m.isLt
def combined : Row := fun m =>
  [127877,138418,169897,273330,275873,265383,573405,561714,234757,238388,172108,169341][m.val]'m.isLt
def publishedD : Row := fun m =>
  [93577,96937,129390,188008,165159,158695,347313,272521,143989,145608,136697,129428][m.val]'m.isLt
def publishedF : Row := fun m =>
  [34300,41481,40507,85322,110714,106688,226092,289193,90768,92780,35411,39913][m.val]'m.isLt

/-- The foreign row determines the domestic row. The column equalities in
Matches prevent truncated subtraction from allowing an overfull column. -/
def dom (f : Row) : Row := fun m => combined m - f m
abbrev Matches (f : Row) :=
  (∀ m, dom f m + f m = combined m) ∧ annual (dom f) = 2007322 ∧ annual f = 1193169

abbrev Both (f : Row) := Pass (dom f) 791647 ∧ Pass f 629304

theorem reported :
    annual oldD = 1979519 ∧ annual oldF = 537312 ∧
    Peak oldD 780682 ∧ Peak oldF 283390 ∧
    annual combined = 3200491 ∧ Matches publishedF ∧
    (∀ m, dom publishedF m = publishedD m) ∧
    Peak publishedD 619834 ∧ Peak publishedF 515285 ∧
    ¬ Pass publishedD 791647 ∧ ¬ Pass publishedF 629304 := by decide

/-- Exact cross multiplication for both strict share comparisons. -/
theorem thresholds (n : Nat) :
    (780682 * 2007322 < n * 1979519 ↔ 791647 ≤ n) ∧
    (283390 * 1193169 < n * 537312 ↔ 629304 ≤ n) := by omega

/-- Compare a pair in the current row with the previous year's top-two share.
The annual denominators are positive by reported and Matches. -/
def Increased (current previous : Row) (oldPeak : Nat) :=
  ∃ i j : Month, i ≠ j ∧
    oldPeak * annual current < (current i + current j) * annual previous

theorem strict_shares (f : Row) (hm : Matches f) :
    Both f ↔ Increased (dom f) oldD 780682 ∧ Increased f oldF 283390 := by
  have d (n : Nat) := (thresholds n).1
  have e (n : Nat) := (thresholds n).2
  simp only [Both, Pass, Increased, hm.2.1, hm.2.2, reported.1, reported.2.1, d, e]

/-- A general lower bound on a compulsory month. The row is bounded by cap.
Away from k, individual entries are at most u and every pair totals at most v. -/
theorem needed {α : Type} (x cap : α → Nat) (k : α) (target u v : Nat)
    (hcap : ∀ m, x m ≤ cap m)
    (single : ∀ m, m ≠ k → cap m ≤ u)
    (pair : ∀ m n, m ≠ n → m ≠ k → n ≠ k → cap m + cap n ≤ v)
    (short : v < target)
    (pass : ∃ m n, m ≠ n ∧ target ≤ x m + x n) :
    target - u ≤ x k := by
  obtain ⟨m, n, hmn, hit⟩ := pass
  have hm := hcap m
  have hn := hcap n
  by_cases mk : m = k
  · subst m
    have := single n (Ne.symm hmn)
    omega
  by_cases nk : n = k
  · subst n
    have := single m hmn
    omega
  have := pair m n hmn mk nk
  omega

/-- Published values in the disclosed month and full capacity elsewhere. -/
def limit (x : Row) (known : Month) : Row :=
  fun i => if i = known then x i else combined i

abbrev Outside (x : Row) (k : Month) (u v : Nat) :=
  (∀ m, m ≠ k → x m ≤ u) ∧
  (∀ m n, m ≠ n → m ≠ k → n ≠ k → x m + x n ≤ v)

theorem limits (f : Row) (hm : Matches f) (m : Month) (obs : f m = publishedF m) :
    (∀ n, dom f n ≤ limit publishedD m n) ∧ (∀ n, f n ≤ limit publishedF m n) := by
  have hs : dom f m = publishedD m := by
    rw [← reported.2.2.2.2.2.2.1 m]
    unfold dom
    rw [obs]
  constructor <;> intro n <;> by_cases h : n = m
  · simp [limit, h, hs]
  · simp only [limit, h, ↓reduceIte]
    have := hm.1 n
    omega
  · simp [limit, h, obs]
  · simp only [limit, h, ↓reduceIte]
    have := hm.1 n
    omega

/-- July's observed answer gives two incompatible lower bounds on August. -/
theorem august_needed (f : Row) (hm : Matches f) (obs : f july = publishedF july) :
    (Pass (dom f) 791647 → 444334 ≤ dom f august) ∧
    (Pass f 629304 → 353431 ≤ f august) := by
  have d : Outside (limit publishedD july) august 347313 623186 := by decide
  have e : Outside (limit publishedF july) august 275873 549203 := by decide
  obtain ⟨hd, he⟩ := limits f hm july obs
  exact ⟨needed _ _ _ 791647 _ _ hd d.1 d.2 (by decide),
         needed _ _ _ 629304 _ _ he e.1 e.2 (by decide)⟩

theorem july_no (f : Row) (hm : Matches f) (obs : f july = publishedF july) :
    ¬ Both f := by
  intro yes
  have h := august_needed f hm obs
  have hx := h.1 yes.1
  have hy := h.2 yes.2
  have hc : dom f august + f august = 561714 := hm.1 august
  omega

theorem august_no (f : Row) (hm : Matches f) (obs : f august = publishedF august) :
    ¬ Both f := by
  intro yes
  have d : Outside (limit publishedD august) july 275873 549203 := by decide
  have e : Outside (limit publishedF august) july 289193 565066 := by decide
  obtain ⟨hd, he⟩ := limits f hm august obs
  have hx := needed _ _ _ 791647 _ _ hd d.1 d.2 (by decide) yes.1
  have hy := needed _ _ _ 629304 _ _ he e.1 e.2 (by decide) yes.2
  have hc : dom f july + f july = 573405 := hm.1 july
  omega

/-! Explicit foreign rows. With July known each group can still pass alone.
The next two rows do the same for August. -/
def keepJulyD : Row := fun m =>
  [127877,138418,139186,85322,110714,106688,226092,0,90768,92780,35411,39913][m.val]'m.isLt
def keepJulyF : Row := fun m =>
  [0,0,0,0,39803,106688,226092,561714,90768,92780,35411,39913][m.val]'m.isLt
def keepAugustD : Row := fun m =>
  [127877,138418,76085,85322,110714,106688,0,289193,90768,92780,35411,39913][m.val]'m.isLt
def keepAugustF : Row := fun m =>
  [0,0,0,0,0,71699,573405,289193,90768,92780,35411,39913][m.val]'m.isLt

abbrev Separate (m : Month) (a b : Row) :=
  Matches a ∧ a m = publishedF m ∧ Pass (dom a) 791647 ∧ ¬ Pass a 629304 ∧
  Matches b ∧ b m = publishedF m ∧ ¬ Pass (dom b) 791647 ∧ Pass b 629304

theorem individually_possible :
    Separate july keepJulyD keepJulyF ∧ Separate august keepAugustD keepAugustF := by decide

/-- Assign July and May entirely to domestic guests, August and April to foreign. -/
def yesA : Row := fun m =>
  [34300,41481,40507,273330,0,106688,0,561714,90768,0,4468,39913][m.val]'m.isLt
def yesB : Row := fun m =>
  [34300,41481,40507,85322,110714,0,0,561714,151027,92780,35411,39913][m.val]'m.isLt

theorem alternatives :
    Matches yesA ∧ Both yesA ∧ Matches yesB ∧ Both yesB ∧
    (∀ m, m ≠ july → m ≠ august → yesA m = publishedF m ∨ yesB m = publishedF m) := by
  decide

/-- A certificate for the published negative verdict. -/
def Certifies (q : List Month) : Prop :=
  ∀ f, Matches f → (∀ m, m ∈ q → f m = publishedF m) → ¬ Both f

theorem singleton (m : Month) : Certifies [m] ↔ m = july ∨ m = august := by
  constructor
  · intro cert
    by_cases hj : m = july
    · exact .inl hj
    by_cases ha : m = august
    · exact .inr ha
    obtain ⟨ma, ya, mb, yb, cover⟩ := alternatives
    rcases cover m hj ha with h | h
    · exact False.elim (cert yesA ma (by simpa using h) ya)
    · exact False.elim (cert yesB mb (by simpa using h) yb)
  · rintro (rfl | rfl) f hm same
    · exact july_no f hm (same _ (by simp))
    · exact august_no f hm (same _ (by simp))

theorem certificate_minimum :
    (∃ q, Certifies q ∧ q.length = 1) ∧ ∀ q, Certifies q → 1 ≤ q.length := by
  refine ⟨⟨[july], (singleton july).2 (.inl rfl), rfl⟩, ?_⟩
  rintro (_ | ⟨m, q⟩) cert
  · exact False.elim (cert yesA alternatives.1 (by simp) alternatives.2.1)
  · simp

/-- Two disclosures can name a particular group that did not pass.
Here the July and August answers actually rule out each group's rise. -/
theorem two_reject_both (f : Row) (hm : Matches f)
    (hj : f july = publishedF july) (ha : f august = publishedF august) :
    ¬ Pass (dom f) 791647 ∧ ¬ Pass f 629304 := by
  have h := august_needed f hm hj
  have hc : dom f august + f august = 561714 := hm.1 august
  change f august = 289193 at ha
  constructor
  · intro hd
    have := h.1 hd
    omega
  · intro he
    have := h.2 he
    omega

def Rejects (q : List Month) (row : Row → Row) (goal : Nat) :=
  ∀ f, Matches f → (∀ m, m ∈ q → f m = publishedF m) → ¬ Pass (row f) goal

def Identifies (q : List Month) := Rejects q dom 791647 ∨ Rejects q id 629304

theorem individual_minimum :
    (∃ q, Identifies q ∧ q.length = 2) ∧ ∀ q, Identifies q → 2 ≤ q.length := by
  constructor
  · refine ⟨[july, august], .inl ?_, rfl⟩
    intro f hm same
    exact (two_reject_both f hm (same _ (by simp)) (same _ (by simp))).1
  · intro q h
    have cert : Certifies q := by
      intro f hf same yes
      rcases h with bad | bad
      · exact bad f hf same yes.1
      · exact bad f hf same yes.2
    match q with
    | [] => exact False.elim (cert yesA alternatives.1 (by simp) alternatives.2.1)
    | [m] =>
      have spots : ∃ a b, Separate m a b := by
        rcases (singleton m).1 cert with rfl | rfl
        · exact ⟨_, _, individually_possible.1⟩
        · exact ⟨_, _, individually_possible.2⟩
      obtain ⟨a, b, ha, sa, da, _, hb, sb, _, fb⟩ := spots
      rcases h with bad | bad
      · exact False.elim (bad a ha (by simpa using sa) da)
      · exact False.elim (bad b hb (by simpa using sb) fb)
    | _ :: _ :: _ => simp

/-! A fixed list must work on every possible answer. For each pair of hidden
months we construct a negative and a positive completion differing by one
night in the foreign row, with the opposite move in the domestic row. -/

def Determines (q : List Month) : Prop :=
  ∀ f g, Matches f → Matches g → (∀ m, m ∈ q → f m = g m) → (Both f ↔ Both g)

/-- Choose April or May as a low foreign month distinct from the second peak. -/
def low (j : Month) : Month := if j = april then may else april

def before (j : Month) : Row := fun m =>
  if m = august then 549303
  else if m = j then 80000
  else if m = july ∨ m = low j then 17933
  else 66000

abbrev Oriented (a b : Month) := a ≠ b ∧ a ≠ july ∧ b ≠ august

/-- Receiver a is a peak month, donor b is outside the peak pair. -/
def second (a b : Month) : Month :=
  if a = august then (if b = april then may else april) else a

def after (a b : Month) : Row := fun m =>
  let v := before (second a b) m
  if m = a then v + 1 else if m = b then v - 1 else v

theorem before_no (j : Month) (hj : j ≠ july) (ha : j ≠ august) :
    Matches (before j) ∧ Pass (dom (before j)) 791647 ∧ ¬ Pass (before j) 629304 := by
  have finite : ∀ t : Month, t ≠ july → t ≠ august →
      Matches (before t) ∧ july ≠ low t ∧
      791647 ≤ dom (before t) july + dom (before t) (low t) ∧
      before t august = 549303 ∧ (∀ m, m ≠ august → before t m ≤ 80000) := by decide
  obtain ⟨hm, ne, hit, peak, bound⟩ := finite j hj ha
  refine ⟨hm, ⟨_, _, ne, hit⟩, ?_⟩
  rintro ⟨m, n, hmn, h⟩
  by_cases ma : m = august
  · subst m
    have := bound n (Ne.symm hmn)
    omega
  by_cases na : n = august
  · subst n
    have := bound m ma
    omega
  have h₁ := bound m ma
  have h₂ := bound n na
  omega

theorem after_yes : ∀ a b : Month, Oriented a b →
    let j := second a b
    Matches (after a b) ∧ july ≠ low j ∧
    791647 ≤ dom (after a b) july + dom (after a b) (low j) ∧
    j ≠ july ∧ j ≠ august ∧ after a b august + after a b j = 629304 := by
  decide

theorem two_hidden (q : List Month) (m n : Month) (hm : m ∉ q) (hn : n ∉ q)
    (hne : m ≠ n) : ¬ Determines q := by
  have orient : ∀ i k : Month, i ≠ k → Oriented i k ∨ Oriented k i := by decide
  have choose : ∃ a b, a ∉ q ∧ b ∉ q ∧ Oriented a b := by
    rcases orient m n hne with h | h
    · exact ⟨m, n, hm, hn, h⟩
    · exact ⟨n, m, hn, hm, h⟩
  obtain ⟨a, b, ha, hb, h⟩ := choose
  obtain ⟨my, ne, hit, hj, hk, v⟩ := after_yes a b h
  obtain ⟨mx, _, fail⟩ := before_no _ hj hk
  have same (i) (hi : i ∈ q) : before (second a b) i = after a b i := by
    have ia : i ≠ a := fun eq => ha (eq ▸ hi)
    have ib : i ≠ b := fun eq => hb (eq ▸ hi)
    simp [after, ia, ib]
  intro fixed
  have yes : Both (after a b) :=
    ⟨⟨_, _, ne, hit⟩, ⟨_, _, Ne.symm hk, Nat.le_of_eq v.symm⟩⟩
  exact fail ((fixed _ _ mx my same).2 yes).2

/-- Equal annual totals recover a single unasked month. -/
theorem last_entry {n : Nat} (x y : Fin n → Nat) (a : Fin n)
    (total : (List.ofFn x).sum = (List.ofFn y).sum)
    (same : ∀ i, i ≠ a → x i = y i) : x a = y a := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    simp only [List.ofFn_succ, List.sum_cons] at total
    cases a using Fin.cases with
    | zero =>
      have tails : (fun i : Fin n => x i.succ) = (fun i : Fin n => y i.succ) :=
        funext fun i => same i.succ (Fin.succ_ne_zero i)
      rw [tails] at total
      exact Nat.add_right_cancel total
    | succ i =>
      rw [same 0 (Ne.symm (Fin.succ_ne_zero i))] at total
      exact ih (fun k => x k.succ) (fun k => y k.succ) i (Nat.add_left_cancel total)
        (fun k hk => same k.succ (fun eq => hk (Fin.succ_inj.mp eq)))

theorem determines_iff (q : List Month) :
    Determines q ↔ ∀ i j : Month, i ∉ q → j ∉ q → i = j := by
  constructor
  · intro ok i j hi hj
    exact Classical.byContradiction fun ne => two_hidden q i j hi hj ne ok
  · intro few f g mf mg same
    have eq : f = g := by
      funext i
      by_cases h : i ∈ q
      · exact same i h
      apply last_entry f g i (mf.2.2.trans mg.2.2.symm)
      intro j ne
      exact same j (Classical.byContradiction fun hj => ne (few j i hj h))
    rw [eq]

private theorem missing (q : List Month) (h : q.length < 12) : ∃ j, j ∉ q := by
  apply Classical.byContradiction
  intro none
  have sub : List.finRange 12 ⊆ q := by
    intro i _
    exact Classical.byContradiction fun hn => none ⟨i, hn⟩
  have len := (List.nodup_finRange 12).length_le_of_subset sub
  rw [List.length_finRange] at len
  omega

theorem fixed_minimum :
    (∃ q, Determines q ∧ q.length = 11) ∧ ∀ q, Determines q → 11 ≤ q.length := by
  constructor
  · exact ⟨[0,1,2,3,4,5,6,7,8,9,10], (determines_iff _).2 (by decide), rfl⟩
  · intro q ok
    by_cases hs : q.length ≤ 10
    · obtain ⟨a, ha⟩ := missing q (by omega)
      obtain ⟨b, hb⟩ := missing (a :: q) (by simp; omega)
      simp only [List.mem_cons, not_or] at hb
      exact False.elim (two_hidden q b a hb.2 ha hb.1 ok)
    omega

#print axioms reported
#print axioms thresholds
#print axioms strict_shares
#print axioms needed
#print axioms limits
#print axioms august_needed
#print axioms july_no
#print axioms august_no
#print axioms individually_possible
#print axioms alternatives
#print axioms singleton
#print axioms certificate_minimum
#print axioms two_reject_both
#print axioms individual_minimum
#print axioms before_no
#print axioms after_yes
#print axioms two_hidden
#print axioms last_entry
#print axioms determines_iff
#print axioms fixed_minimum

end Ardennes
