import SevenProbeBlock
namespace Transfers.SevenSpecial
open SevenSmall SevenTight
open SevenPattern (Strong slots layout values read)
open SevenProbe (P code)
variable {R : Nat} {c : Row 7} {V : Int}
variable {a b u d e f g : Col}
def live (a b k l : Col) (p : P) : Bool :=
  let free := fun i => decide (i ∉ [a,b,k,l])
  [p.a,p.b,p.u].any fun i => free i &&
    cols.any fun q => free q && decide (q ∉ [p.a,p.b,p.u]) &&
      decide (i ≠ p.u ∨ p.strong = true ∨ q ∈ [0,1,2,3,4])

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

def corner : List P :=
  [⟨3,1,4,2,2,1,true⟩,
   ⟨1,3,5,1,1,2,true⟩,
   ⟨0,2,4,1,2,1,true⟩,
   ⟨0,2,5,1,1,1,false⟩,
   ⟨0,2,6,1,1,1,false⟩,
   ⟨1,0,4,1,1,2,true⟩,
   ⟨1,0,5,1,1,2,true⟩]
set_option maxRecDepth 16384 in
theorem corner_blocks : ∀ a, blocks corner a = true := by decide +kernel
#print axioms corner_blocks
end Transfers.SevenSpecial
