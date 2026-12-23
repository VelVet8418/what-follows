import Init

/-!
# A four-query adversary for totals four and five

Each entry in the two catalogs is a permutation of (2, r-3, 1)
on three distinct positions. The code checks bounds and the existence
of a hidden donor and a hidden zero by kernel reduction.
-/
namespace Transfers.SevenSmall

abbrev Col := Fin 7
abbrev Probe := Col × Col × Col

def atRow (r : Nat) (p : Probe) (k : Col) :=
  if k = p.1 then 2 else if k = p.2.1 then r-3 else if k = p.2.2 then 1 else 0

def fits (r : Nat) (p : Probe) : Bool :=
  let x := atRow r p
  decide ([p.1,p.2.1,p.2.2].Nodup ∧ x 6 ≤ 1 ∧ x 0 + x 1 + x 2 ≤ 2)

def third (r : Nat) (a b k : Col) :=
  if a < 3 ∨ b < 3 ∨ k < 3 ∨ k = a ∨ k = b then 0 else if k = 6 then 1 else r-3

def cols : List Col := [0,1,2,3,4,5,6]

def wins (r : Nat) (a b k l : Col) (p : Probe) : Bool :=
  let x := atRow r p
  let free := fun i => decide (i ∉ [a,b,k,l])

  cols.any (fun i => free i && decide (x i = 2)) &&
    cols.any (fun i => free i && decide (x i = 0))

def catalog (r : Nat) : List Probe :=
  let all := cols.flatMap (fun i => cols.flatMap (fun j => cols.map (fun k => (i,j,k))))
  all.filter (fun p => fits r p && if r = 4 then decide (p.2.1 < p.2.2)
    else decide (p.1 < p.2.1))

def test (r : Nat) (a : Col) : Bool :=
  let A := (catalog r).filter fun p => atRow r p a == 0
  cols.all fun b =>
    let B := A.filter fun p => atRow r p b == 0
    cols.all fun k =>
      let K := B.filter fun p => atRow r p k == third r a b k
      cols.all fun l => K.any (wins r a b k l)


set_option maxRecDepth 4096 in
theorem all_tests : ∀ r ∈ [4,5], ∀ a : Col, test r a = true := by
  intro r h
  simp at h
  rcases h with rfl|rfl <;> decide +kernel

#print axioms all_tests

end Transfers.SevenSmall
