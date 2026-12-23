import SixPack
namespace Transfers.Six
open Batch

variable {m R v q h w : Nat} {c x y : Row m} {r j k l i a b t : Fin m} {V : Int}
variable {next : Nat → Tree m}

def NoZero (c : Row m) (R : Nat) (V : Int) (r : Fin m) (v : Nat) (j : Fin m) :=
  ∀ y, Feasible c R y → y r = v → y j = 0 → test c R V y ≠ true

structure Seed (c : Row m) (R : Nat) (V : Int) (r : Fin m) (v : Nat)
    (j a k t : Fin m) (q h : Nat) : Prop where
  ar : a ≠ r
  jr : j ≠ r
  kr : k ≠ r
  ja : j ≠ a
  jk : j ≠ k
  ak : a ≠ k
  jt : j ≠ t
  at' : a ≠ t
  kt : k ≠ t
  root : v ≤ c r
  qj : q ≤ c j
  hk : h ≤ c k
  h2 : 2 ≤ h
  sum : v+q+h=R
  high : V < ↑(c j - q + c a + base c r v t)

theorem Seed.q_high (d : Seed c R V r v j a k t q h) (no : NoZero c R V r v j) :
    q > c a := by
  apply Nat.lt_of_not_ge
  intro qa
  obtain ⟨y,p⟩ := pack d.ar d.kr d.ak d.root qa d.hk d.sum
  apply no y p.ok p.xr (p.off d.ja d.jk d.jr)
  apply p.yes d.ja d.jt d.at'
  rw [p.idle d.ja d.jk,base_off _ _ d.jr,p.yj,p.idle d.at'.symm d.kt.symm]
  have := d.high
  have := d.qj
  omega

/-- After filling b and possibly raising the root, the witness avoids b,
    replacing t=b by the old candidate k when necessary. -/
theorem Seed.atB (d : Seed c R V r v j a k t q h)
    (hb : h ≤ c b)
    {s u : Nat} (le : v ≤ w) (fit : s ≤ c j) (ua : u ≤ c a) (sum : w+s+u+c b=R) :
    ∃ l, j ≠ l ∧ a ≠ l ∧ l ≠ b ∧ V < ↑(c j-s+(c a-u)+base c r w l) := by
  have hi := d.high
  have mass := d.sum
  have qj := d.qj
  by_cases tb : t = b
  · subst t
    refine ⟨k,d.jk,d.ak,d.kt,?_⟩
    rw [base_off _ _ d.kr]
    have cap : base c r v b ≤ c b := Nat.sub_le _ _
    have := d.hk
    omega
  refine ⟨t,d.jt,d.at',tb,?_⟩
  have := base_step c r t le
  omega

theorem Seed.total_high (d : Seed c R V r v j a k t q h) (no : NoZero c R V r v j)
    (ab : a ≠ b) (jb : j ≠ b) (br : b ≠ r) (hb : h ≤ c b) (ba : c b ≤ c a) :
    v+c a+c b < R := by
  have hi := d.q_high no
  have az := d.sum
  apply Nat.lt_of_not_ge
  intro he
  let u := R-v-c b
  have sum : v+u+c b=R := by unfold u; omega
  obtain ⟨y,p⟩ := pack d.ar br ab d.root (show u ≤ c a by omega) (Nat.le_refl _) sum
  obtain ⟨l,jl,al,lb,big⟩ := d.atB hb (Nat.le_refl _) (Nat.zero_le _) (show u ≤ c a by omega)
    (by omega)
  apply no y p.ok p.xr (p.off d.ja jb d.jr)
  apply p.yes d.ja jl al
  rw [p.idle d.ja jb,base_off _ _ d.jr,p.yj,p.idle al.symm lb]
  simpa using big

theorem Seed.root_high (d : Seed c R V r v j a k t q h) (no : NoZero c R V r v j)
    (ab : a ≠ b) (jb : j ≠ b) (br : b ≠ r) (hb : h ≤ c b) (ba : c b ≤ c a)
    (pos : ∀ i, 0 < c i) (size : 6 ≤ m)
    (sol : (Tree.ask r next).Solves c R (test c R V)) (depth : (Tree.ask r next).Within c R 3) :
    c r + c a + c b < R := by
  have hi := d.q_high no
  have az := d.sum
  have gt := d.total_high no ab jb br hb ba
  have h2 := d.h2
  have qj := d.qj
  apply Nat.lt_of_not_ge
  intro he
  let w := R-c a-c b
  have mass : w+c a+c b=R := by unfold w; omega
  have vw : v < w := by omega
  have wr : w ≤ c r := by omega
  have aj : c a ≤ c j := by omega
  have bj : c b ≤ c j := by omega
  apply no_triangle (vote_tight c R 3 V) pos size sol depth (show 0 < w by omega)
    d.ar br d.jr ab d.ja jb
  · obtain ⟨x,p⟩ := pack d.jr d.ar d.ja wr bj (Nat.le_refl _) (show w+c b+c a=R by omega)
    apply p.edge (by omega) (by omega)
    apply p.yes d.jk d.jt d.kt
    rw [p.yj,p.idle d.jk.symm d.ak.symm,base_off _ _ d.kr,p.idle d.jt.symm d.at'.symm]
    have := d.high
    have := d.hk
    have := base_step c r t (Nat.le_of_lt vw)
    omega
  · obtain ⟨x,p⟩ := pack d.jr br jb wr aj (Nat.le_refl _) mass
    obtain ⟨l,jl,al,lb,big⟩ := d.atB hb (Nat.le_of_lt vw) aj
      (Nat.zero_le _) (by omega)
    apply p.edge (by omega) (by omega)
    apply p.yes d.ja jl al
    rw [p.yj,p.idle d.ja.symm ab,base_off _ _ d.ar,p.idle jl.symm lb]
    simpa using big
  obtain ⟨x,p⟩ := pack d.ar br ab wr (Nat.le_refl _) (Nat.le_refl _) mass
  obtain ⟨l,jl,al,lb,big⟩ := d.atB hb (Nat.le_of_lt vw) (Nat.zero_le _)
    (Nat.le_refl _) (by omega)
  apply p.edge (by omega) (by omega)
  apply p.yes d.ja jl al
  rw [p.idle d.ja jb,base_off _ _ d.jr,p.yj,p.idle al.symm lb]
  simpa using big

#print axioms Seed.root_high
