import StrictEight

/-!
# The same five questions fit in three batches

Choose D, then a pair depending on D, then another pair depending
on the three replies. Only the five returned values are used.
-/
namespace Transfers.Rounds

variable {m d r s : Nat} {L : List (Fin m)} {x : Row m} {p q : Scores}

def Plan.play : Nat → Plan m → Row m → Bool
  | _, .stop t, _ => t
  | 0, .ask _ _, _ => false
  | n+1, .ask i choices, x => play n (choices[x i]?.getD (.stop false)) x

namespace Game
variable (g : Game m)

theorem follows (enough : 3 ≤ m) (plan : Plan m)
    (checked : g.check d L r s p q plan = true) (ok : g.State L r s p q x) :
    Plan.play d plan x = g.f x := by
  induction d generalizing L r s p q plan with
  | zero =>
    cases plan with
    | ask => simp [check] at checked
    | stop t =>
      rw [Plan.play,← g.label_eq enough,g.constant_ok checked ok]
  | succ d ih =>
    cases plan with
    | stop t =>
      rw [Plan.play,← g.label_eq enough,g.constant_ok checked ok]
    | ask i next =>
      rw [check,Bool.and_eq_true,decide_eq_true_eq] at checked
      have le := ok.limits checked.1
      have good := tryAll.ok checked.2 le.1
      rw [Bool.or_eq_true,decide_eq_true_eq] at good
      rw [Plan.play]
      exact ih _ (good.resolve_left (Nat.not_lt.mpr le.2)) (ok.step checked.1)

theorem verified_play (enough : 3 ≤ m) (plan : Plan m)
    (checked : g.verify d plan = true) (hx : Feasible g.c g.R x) :
    Plan.play d plan x = g.f x := by
  apply g.follows enough plan checked
  refine ⟨hx.1,hx.2,?_,⟨Nat.le_refl _,Nat.le_refl _⟩,⟨Nat.le_refl _,Nat.le_refl _⟩,rfl,rfl⟩
  have e : ((List.finRange m).map x).sum = g.R := hx.2
  rw [← mass_other_sum (c := g.c) (x := x) (fun j _ => hx.1 j),e,Nat.add_sub_cancel_left]

def collect (i : Fin m) (f : Nat → Plan m) :=
  Plan.ask i ((List.range (g.c i+1)).map f)

theorem collected (i : Fin m) (f : Nat → Plan m) (hx : Feasible g.c g.R x) :
    Plan.play (d+1) (g.collect i f) x = Plan.play d (f (x i)) x := by
  have h : x i < (List.range (g.c i+1)).length := by
    rw [List.length_range]
    exact Nat.lt_succ_of_le (hx.1 _)
  rw [collect,Plan.play,List.getElem?_map,List.getElem?_eq_getElem h,List.getElem_range]
  rfl

end Game

namespace StrictEight

def second (v : Nat) : Fin 8 × Fin 8 := if v < 5 then (0,4) else (1,2)

def third (v a b : Nat) : Fin 8 × Fin 8 :=
  if v < 5 then (if 12 ≤ a+b ∧ a+b ≤ 14 then (5,6) else (1,2))
  else (if v + max a b = 14 then (5,6) else (0,4))

/- Table indexed by the first three replies. Bit 13*i+j records the
positive final reply (i,j). Out-of-range accesses default to zero. -/
private def masks : List (List (List Nat)) :=
  [[[0, 0, 0, 2658455991569831748113457129774383104, 3988008505908406048897250325658861568], [0, 0, 0, 0, 1329227995784915872904088535257055232], [0, 0, 0, 0, 0], [0, 0, 0, 0, 498460498419343452338927647609324032], [0, 0, 0, 166153499473114484112975882535043584, 166173781882718135783399829786329856], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 201359364], [0, 0, 0, 201359364, 8195], [268435456, 268435456, 201359364, 8195, 8195]],
   [[0, 0, 0, 0, 1329227995784915872904088535257055232], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 166153499473114484112975882535043584], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 67108868], [0, 0, 0, 67108868, 1], [268435456, 0, 67108868, 1, 1]],
   [[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]],
   [[0, 0, 0, 0, 498460498419343452338927647609324032], [0, 0, 0, 0, 166153499473114484112975882535043584], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]],
   [[0, 0, 0, 166153499473114484112975882535043584, 166173781882718135783399829786329856], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]],
   [[0, 0, 0, 0, 0, 0, 0, 0, 0, 201359364], [0, 0, 0, 0, 0, 0, 0, 0, 0, 67108868], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [201359364, 67108868, 0, 0, 0, 0, 0, 0, 0, 0]],
   [[4835703278458516698824704, 0, 0, 0, 0, 0, 16, 0, 201359364, 8195], [0, 0, 0, 0, 0, 0, 0, 0, 67108868, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [16, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [201359364, 67108868, 0, 0, 0, 0, 0, 0, 0, 0], [8195, 1, 0, 0, 0, 0, 0, 0, 0, 0]],
   [[7254145213498133753888768, 590295810358705651712, 0, 0, 0, 131088, 24, 201359364, 8195, 8195], [590295810358705651712, 0, 0, 0, 0, 16, 0, 67108868, 1, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [131088, 16, 0, 0, 0, 0, 0, 0, 0, 0], [24, 0, 0, 0, 0, 0, 0, 0, 0, 0], [201359364, 67108868, 0, 0, 0, 0, 0, 0, 0, 0], [8195, 1, 0, 0, 0, 0, 0, 0, 0, 0], [8195, 1, 0, 0, 0, 0, 0, 0, 0, 0]]]

def lookup (v a b : Nat) :=
  (((masks[v]?.getD [])[a]?.getD [])[b]?.getD 0)

def answer (k i j : Nat) := k.testBit (13*i+j)

def lastPlan (v a b : Nat) : Plan 8 :=
  let t := third v a b
  let k := lookup v a b
  if k = 0 then .stop false else
  game.collect t.1 fun i => game.collect t.2 fun j => .stop (answer k i j)

def schedule : Plan 8 :=
  game.collect 3 fun v =>
  game.collect (second v).1 fun a =>
  game.collect (second v).2 fun b => lastPlan v a b

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 4096 in
private theorem checked : game.verify 5 schedule = true := by decide +kernel

theorem rule {x : Row 8} (hx : Feasible game.c game.R x) :
    let v := x 3
    let a := x (second v).1
    let b := x (second v).2
    let t := third v a b
    game.f x = answer (lookup v a b) (x t.1) (x t.2) := by
  dsimp only
  rw [← game.verified_play (by decide) _ checked hx,schedule]
  rw [game.collected _ _ hx,game.collected _ _ hx,game.collected _ _ hx]
  simp only [lastPlan]
  split
  · rename_i eq
    rw [Plan.play,eq]
    simp [answer]
  rw [game.collected _ _ hx,game.collected _ _ hx,Plan.play]

theorem three_batches : AtMost game.c game.R game.f 3 5 := by
  refine ⟨[3],by decide,fun first => ?_⟩
  let v := first[0]?.getD 0
  let u := second v
  refine ⟨[u.1,u.2],by simp,fun next => ?_⟩
  let a := next[0]?.getD 0
  let b := next[1]?.getD 0
  let t := third v a b
  apply one.mpr
  refine ⟨[t.1,t.2],by simp,?_⟩
  have key (x : Row 8)
      (hx : after (after (Feasible game.c game.R) [3] first) [u.1,u.2] next x) :
      game.f x = answer (lookup v a b) (x t.1) (x t.2) := by
    have h : x 3 = v := by simp [v,← hx.1.2]
    have i : x u.1 = a := by simp [a,← hx.2]
    have j : x u.2 = b := by simp [b,← hx.2]
    have out := rule hx.1.1
    dsimp only at out
    rw [h] at out
    change game.f x = answer (lookup v (x u.1) (x u.2))
      (x (third v (x u.1) (x u.2)).1) (x (third v (x u.1) (x u.2)).2) at out
    rw [i,j] at out
    exact out
  intro x y hx hy agree
  rw [key x hx,key y hy,agree t.1 (by simp),agree t.2 (by simp)]

theorem round_costs (n : Nat) (pos : 1 ≤ n) :
    MinimumCost game.c game.R game.f n (if n ≤ 2 then 7 else 5) := by
  by_cases few : n ≤ 2
  · simp [few]
    have works : AtMost game.c game.R game.f 1 7 :=
      Rounds.fixed.mpr ⟨_,by decide, prefix_all_but_one (order := List.finRange 8) (.refl _)⟩
    exact ⟨Can.more works pos,fun _ h => batch_lower (two.mp (Can.more h few))⟩
  simp [few]
  refine ⟨Can.more three_batches (show 3 ≤ n by omega),?_⟩
  intro e h
  exact exact_costs.1.2 e (adaptive.mp (Can.seq h).can)

#print axioms rule
#print axioms three_batches
#print axioms round_costs
end StrictEight
end Transfers.Rounds
