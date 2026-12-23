import RoundBounds
import MassTools

/-!
# Checking an upper strategy

For each terminal node verify the proposed label by certified score bounds,
subdividing only if the bounds do not yet resolve the decision. This
includes all feasible inputs, even for replies with no passing row.
-/
namespace Transfers.Rounds
variable {m d r s : Nat} {L : List (Fin m)} {x : Row m} {i : Fin m} {t : Bool}
  {p q : Scores}

def tryAll (hi : Nat) (p : Nat → Bool) : Bool :=
  (List.range (hi+1)).all p

theorem tryAll.ok {hi v : Nat} {p : Nat → Bool} (h : tryAll hi p = true)
    (le : v ≤ hi) : p v = true :=
  List.all_eq_true.mp h v (List.mem_range.mpr (Nat.lt_succ_of_le le))

inductive Plan (m : Nat) where
  | stop (t : Bool)
  | ask (i : Fin m) (next : List (Plan m))
  deriving Inhabited

namespace Game
variable {g : Game m}

structure State (g : Game m) (L : List (Fin m)) (r s : Nat)
    (p q : Scores) (x : Row m) : Prop where
  fits : ∀ j, x j ≤ g.c j
  left : (L.map x).sum = r
  right : (L.map (other g.c x)).sum = s
  fst : Sorted p
  snd : Sorted q
  first : scores x (List.finRange m) = walk x L p
  second : scores (other g.c x) (List.finRange m) = walk (other g.c x) L q

theorem drop (mem : i ∈ L) (x : Row m) :
    x i + ((L.erase i).map x).sum = (L.map x).sum := by
  simpa only [List.map_cons,List.sum_cons] using ((List.perm_cons_erase mem).map x).sum_nat.symm

theorem State.step (ok : g.State L r s p q x) (mem : i ∈ L) :
    g.State (L.erase i) (r-x i) (s-(g.c i-x i))
      (push (x i) p) (push (g.c i-x i) q) x := by
  refine ⟨ok.fits,?_,?_,ok.fst.step _,ok.snd.step _,ok.first.trans (walk_move _ _ mem),
    ok.second.trans (walk_move _ _ mem)⟩
  · rw [← ok.left,← drop mem x,Nat.add_sub_cancel_left]
  change _ = s - other g.c x i
  rw [← ok.right,← drop mem (other g.c x),Nat.add_sub_cancel_left]

theorem State.limits (ok : g.State L r s p q x) (mem : i ∈ L) :
    x i ≤ min (g.c i) r ∧ g.c i - x i ≤ s := by
  have a := (drop mem x).trans ok.left
  have b := (drop mem (other g.c x)).trans ok.right
  change g.c i - x i + _ = s at b
  exact ⟨Nat.le_min.mpr ⟨ok.fits i,by omega⟩,by omega⟩

variable (g)

def settled (t : Bool) (L : List (Fin m)) (r s : Nat) (p q : Scores) : Bool :=
  if t then decide (g.u ≤ p.three ∧ g.v ≤ q.three)
  else decide (ceiling g.c L p r < g.u ∨ ceiling g.c L q s < g.v)

theorem settled_ok (ok : g.State L r s p q x) (checked : g.settled t L r s p q = true) :
    g.label x = t := by
  rw [label,ok.first,ok.second]
  cases t with
  | true =>
    have h := (walk_mass ok.fst x L).1
    have k := (walk_mass ok.snd (other g.c x) L).1
    simp only [settled,ite_true,decide_eq_true_eq] at checked ⊢
    omega
  | false =>
    have h := ceiling_ok ok.fst ok.fits ok.left
    have k := ceiling_ok ok.snd (c := g.c) (x := other g.c x) (fun j => Nat.sub_le _ _) ok.right
    simp [settled] at checked ⊢
    omega

def constant (t : Bool) : List (Fin m) → Nat → Nat → Scores → Scores → Bool
  | [], r, s, p, q => g.settled t [] r s p q
  | j::rest, r, s, p, q =>
    g.settled t (j::rest) r s p q ||
    tryAll (min (g.c j) r) fun v => decide (s < g.c j-v) ||
      constant t rest (r-v) (s-(g.c j-v)) (push v p) (push (g.c j-v) q)

theorem constant_ok (checked : g.constant t L r s p q = true)
    (ok : g.State L r s p q x) : g.label x = t := by
  induction L generalizing r s p q with
  | nil => exact g.settled_ok ok checked
  | cons j rest ih =>
    rw [constant,Bool.or_eq_true] at checked
    rcases checked with done|more
    · exact g.settled_ok ok done
    have le := ok.limits (i := j) List.mem_cons_self
    have h := tryAll.ok more le.1
    rw [Bool.or_eq_true,decide_eq_true_eq] at h
    exact ih (h.resolve_left (Nat.not_lt.mpr le.2))
      (by simpa using ok.step (i := j) List.mem_cons_self)

def check : Nat → List (Fin m) → Nat → Nat → Scores → Scores → Plan m → Bool
  | _, L, r, s, p, q, .stop t => g.constant t L r s p q
  | 0, _, _, _, _, _, .ask _ _ => false
  | d+1, L, r, s, p, q, .ask j next =>
    decide (j ∈ L) && tryAll (min (g.c j) r) fun v =>
      decide (s < g.c j-v) || check d (L.erase j) (r-v) (s-(g.c j-v))
        (push v p) (push (g.c j-v) q) (next[v]?.getD (.stop false))

theorem check_ok (enough : 3 ≤ m) (plan : Plan m)
    (checked : g.check d L r s p q plan = true) :
    Seq (g.State L r s p q) g.f d := by
  induction d generalizing L r s p q plan with
  | zero =>
    cases plan with
    | ask => simp [check] at checked
    | stop t =>
      apply Same.seq
      intro x y hx hy
      rw [check] at checked
      rw [← g.label_eq enough,← g.label_eq enough,g.constant_ok checked hx,g.constant_ok checked hy]
  | succ d ih =>
    cases plan with
    | stop t =>
      apply Same.seq
      intro x y hx hy
      rw [check] at checked
      rw [← g.label_eq enough,← g.label_eq enough,g.constant_ok checked hx,g.constant_ok checked hy]
    | ask j next =>
      rw [check,Bool.and_eq_true,decide_eq_true_eq] at checked
      apply Seq.ask j
      intro v
      by_cases reach : ∃ x, reply (g.State L r s p q) j v x
      · obtain ⟨x,hx⟩ := reach
        have le := hx.1.limits checked.1
        rw [hx.2] at le
        have h := tryAll.ok checked.2 le.1
        rw [Bool.or_eq_true,decide_eq_true_eq] at h
        refine (ih _ (h.resolve_left (Nat.not_lt.mpr le.2))).weaken ?_ (Nat.le_refl _)
        rintro y ⟨hy,eq⟩
        rw [← eq]
        exact hy.step checked.1
      exact Same.seq (fun y _ hy => False.elim (reach ⟨y,hy⟩))

def verify (d : Nat) (plan : Plan m) :=
  g.check d (List.finRange m) g.R (((List.finRange m).map g.c).sum-g.R) blank blank plan

theorem verify_ok (enough : 3 ≤ m) (plan : Plan m) (checked : g.verify d plan = true) :
    Seq (Feasible g.c g.R) g.f d := by
  apply (g.check_ok enough plan checked).weaken _ (Nat.le_refl _)
  intro x hx
  refine ⟨hx.1,hx.2,?_,⟨Nat.le_refl _,Nat.le_refl _⟩,⟨Nat.le_refl _,Nat.le_refl _⟩,rfl,rfl⟩
  have e : ((List.finRange m).map x).sum = g.R := hx.2
  rw [← mass_other_sum (c := g.c) (x := x) (fun j _ => hx.1 j),e,Nat.add_sub_cancel_left]

#print axioms verify_ok

end Game
end Transfers.Rounds
