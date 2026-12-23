import RoundEvidence

/-!
# Checking strategies for the adversary

Every checked node supplies a proposition that can be reused at several
parents. At a weak node, only two distinct positions both lacking a
strong single-position obstruction need a joint witness.
-/
namespace Transfers.Rounds.Game
variable {m d z : Nat} {g : Game m}
  {children : List (Ticket g d)} {i j : Fin m}

def covered (z : Nat) (children : List (Ticket g d)) (strong : Bool) :=
  ((List.finRange m).any fun i => digit z i == 0) &&
  (List.finRange m).all fun i =>
    digit z i != 0 || children.any fun a => ((strong == false) || (a.weak == false)) && a.meets z i

theorem covered_ok {strong : Bool} (h : covered z children strong = true) :
    (∃ i : Fin m, digit z i = 0) ∧
      ∀ i : Fin m, digit z i = 0 →
        ∃ a ∈ children, (strong = false ∨ a.weak = false) ∧ a.meets z i = true := by
  simp only [covered,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,Bool.or_eq_true,
    bne_iff_ne,beq_iff_eq] at h
  obtain ⟨⟨k,_,hk⟩,all⟩ := h
  exact ⟨⟨k,hk⟩,fun i hi => (all i (List.mem_finRange i)).resolve_left (fun out => out hi)⟩

def strong (g : Game m) (z : Nat) (children : List (Ticket g d))
    (checked : covered z children true = true) : Ticket g (d+1) := by
  refine ⟨z,false,?_⟩
  obtain ⟨some,hit⟩ := covered_ok checked
  apply bars_all some g.pinned
  intro i open'
  obtain ⟨a,_,test,inside⟩ := hit i open'
  exact a.bar inside (test.resolve_left (by decide))

def forced (z : Nat) (children : List (Ticket g d)) (i : Fin m) :=
  children.any fun a => (a.weak == false) && a.meets z i

theorem forced_ok (checked : forced z children i = true) :
    Bars (g.region z) g.f d i := by
  simp only [forced,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at checked
  obtain ⟨a,_,big,test⟩ := checked
  exact a.bar test big

def paired (z : Nat) (children : List (Ticket g (d+1))) (duos : List (Ticket g d)) :=
  (List.finRange m).all fun i =>
    digit z i != 0 || forced z children i ||
    (List.finRange m).all fun j =>
      digit z j != 0 || i == j || forced z children j ||
      duos.any fun a => (a.weak == false) && a.meets z i && digit a.code j != 0

theorem paired_ok {singles : List (Ticket g (d+1))}
    (checked : paired z singles children = true) (hi : digit z i = 0)
    (hj : digit z j = 0) (ne : i ≠ j) :
    Blocks (g.region z) g.f d i j := by
  have left := List.all_eq_true.mp checked i (List.mem_finRange i)
  simp only [Bool.or_eq_true,bne_iff_ne,hi,ne_eq,not_true_eq_false,false_or] at left
  rcases left with one|both
  · exact (forced_ok one).pair j
  have right := List.all_eq_true.mp both j (List.mem_finRange j)
  simp only [Bool.or_eq_true,bne_iff_ne,beq_iff_eq,hj,ne,ne_eq,not_true_eq_false,
    false_or,List.any_eq_true,Bool.and_eq_true] at right
  rcases right with one|⟨a,_,⟨big,test⟩,other⟩
  · exact ((forced_ok one).pair i).symm
  exact a.block test other big

def weak (g : Game m) (z : Nat) (singles : List (Ticket g (d+1)))
    (duos : List (Ticket g d))
    (checked : (covered z singles false && paired z singles duos) = true) :
    Ticket g (d+2) := by
  refine ⟨z,true,?_⟩
  rw [Bool.and_eq_true] at checked
  obtain ⟨some,hit⟩ := covered_ok checked.1
  apply need_all some g.pinned _ (fun _ _ => paired_ok checked.2)
  intro i open'
  obtain ⟨a,_,_,test⟩ := hit i open'
  exact ⟨_,a.need.sub (a.reply_ok test)⟩

theorem from_node (a : Ticket g d) :
    Need (Feasible g.c g.R) g.f d := by
  apply a.need.sub
  exact fun _ hx => hx.1

#print axioms strong
#print axioms weak
#print axioms from_node
end Transfers.Rounds.Game
