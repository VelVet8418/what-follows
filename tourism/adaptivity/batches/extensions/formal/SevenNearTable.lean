import SevenSmallTable

namespace Transfers.SevenSmall

def allowed (r : Nat) (p : Probe) : Bool :=
  [1,2,3].any fun i => (([(0 : Col),1,2,3].erase i).all fun k => atRow r p k == 0)

def nearTest (r : Nat) (a : Col) : Bool :=
  let A := (catalog r).filter (allowed r)
  [0,1,2].any fun v =>
    let B := A.filter fun p => atRow r p a == v
    cols.all fun b =>
      [0,1,2].any fun w =>
        let C := B.filter fun p => atRow r p b == w
        cols.all fun k =>
          [0,1,2].any fun z =>
            let K := C.filter fun p => atRow r p k == z
            cols.all fun l => K.any (wins r a b k l)

set_option maxRecDepth 8192 in
theorem near_tests : ∀ r ∈ [4,5], ∀ a : Col, nearTest r a = true := by
  intro r h
  simp at h
  rcases h with rfl|rfl <;> decide +kernel

#print axioms near_tests

end Transfers.SevenSmall
