import Std

/-!
Interval arithmetic for the nine-column family.  A bit represents a possible
residual total.  Union models a choice of reply, intersection a requirement
on every possible query, and a shift puts back a range of integer replies.
This file concerns the reduction of those expressions.  It does not run the
game solver or assert values of its outputs.
-/
namespace Transfers.Ladder

set_option maxHeartbeats 2500000

structure Point where
  j : Nat
  gap : Nat

def Point.b (p : Point) := p.j + p.gap

def Point.trim (p : Point) (t : Nat) : Point :=
  ⟨min p.j t, min p.gap (t+3)⟩

def Point.target (p : Point) (r : Nat) := 2*p.b-1+r

/-- Endpoint k*b + h*j + a - d. -/
structure Endpt where
  k : Nat
  h : Nat
  a : Nat
  d : Nat

def Endpt.value (w : Endpt) (p : Point) :=
  w.k * p.b + w.h * p.j + w.a - w.d

def Endpt.valid (w : Endpt) (t : Nat) :=
  w.h ≤ 1 ∧ w.a ≤ t ∧ w.d ≤ 3*w.k

def Endpt.plus (u v : Endpt) : Endpt :=
  ⟨u.k + v.k, u.h + v.h, u.a + v.a, u.d + v.d⟩

variable {t r : Nat} {p q : Point} {u v : Endpt}

theorem Endpt.add_value (hp : 3 ≤ p.b) (hu : u.valid t) (hv : v.valid t) :
    (u.plus v).value p = u.value p + v.value p := by
  have h₁ := Nat.mul_le_mul_right u.k hp
  have h₂ := Nat.mul_le_mul_right v.k hp
  rw [Nat.mul_comm p.b] at h₁ h₂
  unfold valid at hu hv
  simp only [value, plus, Nat.add_mul]
  omega

theorem Endpt.large (hk : 3 ≤ u.k) (h : u.valid t) :
    3*(p.b-3) ≤ u.value p := by
  have aux := Nat.mul_le_mul_right (p.b-3) hk
  rw [Nat.mul_sub u.k p.b 3, Nat.mul_comm u.k 3] at aux
  unfold valid at h
  unfold value
  omega

theorem Point.changed (ht : 23 ≤ t) (hp : 4 ≤ p.gap) (h : p.trim t ≠ p) :
    t+3 ≤ (p.trim t).b ∧ t+3 ≤ p.b := by
  have flag : t < p.j ∨ t+3 < p.gap := by
    by_cases a : p.j ≤ t
    · by_cases b : p.gap ≤ t+3
      · exact False.elim (h (by simp [trim, Nat.min_eq_left a, Nat.min_eq_left b]))
      · omega
    · omega
  simp only [b, trim]
  omega

theorem Endpt.keep (hu : u.valid t) (ht : 23 ≤ t) (hp : 4 ≤ p.gap)
    (hr : r ≤ 2) :
    min (u.value p) t = min (u.value (p.trim t)) t ∧
    (p.target r ≤ u.value p ↔ (p.trim t).target r ≤ u.value (p.trim t)) := by
  by_cases same : p.trim t = p
  · simp [same]
  obtain ⟨hq,ho⟩ := Point.changed ht hp same
  by_cases k : 3 ≤ u.k
  · have i := u.large k (p := p) hu
    have j := u.large k (p := p.trim t) hu
    unfold Point.target
    omega
  unfold valid at hu
  have alt : u.k=0 ∨ u.k=1 ∨ u.k=2 := by omega
  have other : u.h=0 ∨ u.h=1 := by omega
  have jCases : ((p.trim t).j = p.j ∧ p.j ≤ t) ∨
      ((p.trim t).j = t ∧ t ≤ p.j) := by
    rcases Nat.le_total p.j t with e|e
    · exact .inl ⟨Nat.min_eq_left e,e⟩
    · exact .inr ⟨Nat.min_eq_right e,e⟩
  have gCases : ((p.trim t).gap = p.gap ∧ p.gap ≤ t+3) ∨
      ((p.trim t).gap = t+3 ∧ t+3 ≤ p.gap) := by
    rcases Nat.le_total p.gap (t+3) with e|e
    · exact .inl ⟨Nat.min_eq_left e,e⟩
    · exact .inr ⟨Nat.min_eq_right e,e⟩
  rcases alt with eq|eq|eq <;> rcases other with h|h <;>
    simp only [value, Point.target, Point.b, eq, h, Nat.zero_mul, Nat.one_mul] at * <;>
    rcases jCases with ⟨hj,hj'⟩|⟨hj,hj'⟩ <;>
    rcases gCases with ⟨hg,hg'⟩|⟨hg,hg'⟩ <;>
    simp only [hj,hg] at hq ⊢ <;> constructor
  all_goals first | omega | (constructor <;> intro he <;> omega)

theorem Point.keep_low (ht : 23 ≤ t) (hp : 4 ≤ p.gap) (r : Nat) :
    min (p.target r) t = min ((p.trim t).target r) t := by
  by_cases same : p.trim t = p
  · rw [same]
  obtain ⟨hq,ho⟩ := changed ht hp same
  unfold target
  omega

/-- A union/intersection expression over integer totals. -/
inductive Expr
| empty
| origin
| join (f g : Expr)
| meet (f g : Expr)
| shift (a : Nat) (w : Endpt) (f : Expr)

namespace Expr

def holds (p : Point) : Expr → Nat → Prop
  | .empty, _ => False
  | .origin, n => n = 0
  | .join f g, n => holds p f n ∨ holds p g n
  | .meet f g, n => holds p f n ∧ holds p g n
  | .shift a w f, n => ∃ x, holds p f x ∧ x+a ≤ n ∧ n ≤ x+w.value p

/-- Budget for lower endpoints. -/
def low : Expr → Nat
  | .empty | .origin => 0
  | .join f g | .meet f g => max (low f) (low g)
  | .shift a _ f => low f + a

/-- Possible upper endpoints, including ones removed by intersections. -/
def upper : Expr → Endpt → Prop
  | .empty, _ => False
  | .origin, z => z = ⟨0,0,0,0⟩
  | .join f g, z | .meet f g, z => upper f z ∨ upper g z
  | .shift _ w f, z => ∃ e, upper f e ∧ e.plus w = z

def well (t : Nat) : Expr → Prop
  | .empty | .origin => True
  | .join f g | .meet f g => well t f ∧ well t g
  | .shift a w f =>
      well t f ∧ w.valid t ∧ low f + a ≤ t ∧ ∀ z, upper f z → (z.plus w).valid t

def widths (p : Point) : Expr → Prop
  | .empty | .origin => True
  | .join f g | .meet f g => widths p f ∧ widths p g
  | .shift a w f => widths p f ∧ a ≤ w.value p

variable {f : Expr} {n m : Nat}

theorem well.bounds (h : well t f) :
    low f ≤ t ∧ ∀ z, upper f z → z.valid t := by
  induction f with
  | empty => simp [low,upper]
  | origin =>
    simp [low,upper,Endpt.valid]
  | join f g ih ig | meet f g ih ig =>
    simp only [well] at h
    obtain ⟨af,bf⟩ := ih h.1
    obtain ⟨ag,bg⟩ := ig h.2
    simp only [low,upper]
    exact ⟨Nat.max_le.mpr ⟨af,ag⟩,fun z hz => hz.elim (bf z) (bg z)⟩
  | shift a w f ih =>
    simp only [well] at h
    refine ⟨h.2.2.1,?_⟩
    intro z hz
    simp only [upper] at hz
    obtain ⟨e,he,rfl⟩ := hz
    exact h.2.2.2 _ he

/-- A possible original total need only fit under the new upper endpoints
whose original values reached it.  This avoids choosing the same maximizer
at two different capacity scales. -/
theorem transport (hp : 3 ≤ p.b) (hq : 3 ≤ q.b)
    (clip : ∀ z : Endpt, z.valid t → min (z.value p) t = min (z.value q) t)
    (hf : well t f) (hw : widths q f)
    (left : min n (low f) ≤ m)
    (right : ∀ z, upper f z → n ≤ z.value p → m ≤ z.value q) :
    holds p f n → holds q f m := by
  induction f generalizing n m with
  | empty => simp [holds]
  | origin =>
    simp only [holds]
    intro hn
    have h := right ⟨0,0,0,0⟩ (by simp [upper]) (by omega)
    simpa [Endpt.value] using h
  | join f g ih ig | meet f g ih ig =>
    simp only [well] at hf
    simp only [widths] at hw
    simp only [low] at left
    simp only [upper] at right
    have a := ih hf.1 hw.1 (n:=n) (m:=m) (by omega)
      (fun z hz => right z (.inl hz))
    have b := ig hf.2 hw.2 (n:=n) (m:=m) (by omega)
      (fun z hz => right z (.inr hz))
    simp only [holds]
    first | exact Or.imp a b | exact And.imp a b
  | shift a w f ih =>
    simp only [well] at hf
    simp only [widths] at hw
    simp only [low] at left
    simp only [upper] at right
    simp only [holds]
    rintro ⟨x,hx,lo,hi⟩
    let y := max (min x (low f)) (m - w.value q)
    have wy := hw.2
    have ym : y+a ≤ m := by unfold y; omega
    have my : m ≤ y + w.value q := by unfold y; omega
    refine ⟨y,ih hf.1 hw.1 (n:=x) (m:=y) (by unfold y; omega) ?_ hx,ym,my⟩
    intro z hz xz
    obtain ⟨lt,valid⟩ := well.bounds hf.1
    have vz := valid z hz
    have eq := clip z vz
    have hi' : n ≤ (z.plus w).value p := by
      rw [Endpt.add_value hp vz hf.2.1]
      omega
    have sum := right _ ⟨z,hz,rfl⟩ hi'
    rw [Endpt.add_value hq vz hf.2.1] at sum
    unfold y
    omega

theorem normalized (ht : 23 ≤ t) (hp : 4 ≤ p.gap) (hr : r ≤ 2)
    (hf : well t f) (hpw : widths p f) (hqw : widths (p.trim t) f) :
    holds p f (p.target r) ↔ holds (p.trim t) f ((p.trim t).target r) := by
  have pb : 3 ≤ p.b := by unfold Point.b; omega
  have qb : 3 ≤ (p.trim t).b := by simp only [Point.b,Point.trim]; omega
  have keep := Point.keep_low ht hp r
  obtain ⟨lt,valid⟩ := well.bounds hf
  constructor
  · apply transport pb qb (fun z h => (Endpt.keep h ht hp hr).1) hf hqw (by omega)
    exact fun z hz => (Endpt.keep (valid z hz) ht hp hr).2.mp
  · apply transport qb pb (fun z h => (Endpt.keep h ht hp hr).1.symm) hf hpw (by omega)
    exact fun z hz => (Endpt.keep (valid z hz) ht hp hr).2.mpr

#print axioms normalized
end Expr
end Transfers.Ladder
