import SevenStrong
namespace Transfers.SevenProbe
open SevenSmall
structure P where
  a : Col
  b : Col
  u : Col
  x : Nat
  y : Nat
  z : Nat
  strong : Bool

def code (p : P) (i : Col) : Nat :=
  if i = p.a then p.x else if i = p.b then p.y else if i = p.u then p.z else 0

def live (a b k l : Col) (p : P) : Bool :=
  let free := fun i => decide (i ∉ [a,b,k,l])
  [p.a,p.b,p.u].any (fun i => free i && decide (i ≠ 6 ∨ p.strong = true)) &&
    cols.any (fun i => free i && decide (i ∉ [p.a,p.b,p.u]))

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

def star : List P :=
  [⟨0,1,5,1,1,1,true⟩,
   ⟨0,1,6,2,1,1,false⟩,
   ⟨0,2,5,1,1,1,true⟩,
   ⟨0,2,6,2,1,1,false⟩,
   ⟨0,3,5,1,1,1,true⟩,
   ⟨0,3,6,2,1,1,false⟩]
set_option maxRecDepth 16384 in
theorem star_blocks : ∀ a, blocks star a = true := by decide +kernel
#print axioms star_blocks
def path : List P :=
  [⟨1,0,5,1,2,1,true⟩,
   ⟨1,0,6,1,2,1,true⟩,
   ⟨1,2,5,1,2,1,true⟩,
   ⟨1,2,6,1,2,1,true⟩,
   ⟨2,1,5,1,2,1,true⟩,
   ⟨2,1,6,1,2,1,true⟩,
   ⟨2,3,5,1,2,1,true⟩,
   ⟨2,3,6,1,2,1,true⟩]
set_option maxRecDepth 16384 in
theorem path_blocks : ∀ a, blocks path a = true := by decide +kernel
#print axioms path_blocks
def cross : List P :=
  [⟨0,2,1,1,1,1,true⟩,
   ⟨0,3,1,1,1,1,true⟩,
   ⟨0,4,1,1,1,1,true⟩,
   ⟨0,2,6,1,2,1,false⟩,
   ⟨0,3,6,1,2,1,false⟩,
   ⟨1,4,6,1,2,1,false⟩]
set_option maxRecDepth 16384 in
theorem cross_blocks : ∀ a, blocks cross a = true := by decide +kernel
#print axioms cross_blocks
def extra : List P :=
  [⟨0,1,5,1,1,1,true⟩,
   ⟨0,1,6,1,1,1,true⟩,
   ⟨0,2,5,1,1,1,true⟩,
   ⟨0,2,6,1,1,1,true⟩,
   ⟨0,1,3,1,1,1,true⟩]
set_option maxRecDepth 16384 in
theorem extra_blocks : ∀ a, blocks extra a = true := by decide +kernel
#print axioms extra_blocks
end Transfers.SevenProbe
