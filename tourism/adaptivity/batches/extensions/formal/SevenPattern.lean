import SevenSmallTable
namespace Transfers.SevenPattern
open SevenSmall

abbrev P := Col × Col × Bool
def code (p : P) (k : Col) : Nat :=
  if k = 0 then (if p.2.1 = 6 then 2 else 1) else if k = p.1 then (if p.2.2 then 2 else 1)
  else if k = p.2.1 then 1 else 0

def grid : List P :=
  [(1,4,false),(1,5,false),(2,4,false),(2,5,false),(3,4,false),(3,5,false)]

def fork : List P :=
  [(1,4,false),(1,5,false),(2,4,false),(2,5,false),(1,3,true),(2,3,true)]

def live (a b k l : Col) (p : P) : Bool :=
  let free := fun i => decide (i ∉ [a,b,k,l])
  [0,p.1,p.2.1].any free &&
    cols.any (fun i => free i && decide (i ∉ [0,p.1,p.2.1]))

def blocks (A : List P) (a : Col) : Bool :=
  [0,1,2].any fun v =>
    let B := A.filter fun p => code p a == v
    cols.all fun b =>
      [0,1,2].any fun w =>
        let C := B.filter fun p => code p b == w
        cols.all fun k =>
          [0,1,2].any fun z =>
            let K := C.filter fun p => code p k == z
            cols.all fun l => K.any (live a b k l)

set_option maxRecDepth 8192 in
theorem grid_blocks : ∀ a, blocks grid a = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem fork_blocks : ∀ a, blocks fork a = true := by decide +kernel

#print axioms grid_blocks
#print axioms fork_blocks
def mobile (j : Col) : List P :=
  [(1,2,false),(1,3,false),(1,4,false),(j,6,true)]
set_option maxRecDepth 8192 in
theorem mobile_one : ∀ a, blocks (mobile 1) a = true := by decide +kernel
set_option maxRecDepth 8192 in
theorem mobile_five : ∀ a, blocks (mobile 5) a = true := by decide +kernel
#print axioms mobile_one
#print axioms mobile_five
end Transfers.SevenPattern
