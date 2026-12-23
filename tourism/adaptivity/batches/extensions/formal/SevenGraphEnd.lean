import SevenGraphLogic
import SevenGraphThree
import SevenGraphChain
namespace Transfers.SevenTight
open SevenSmall SevenPattern
variable {R : Nat} {c : Row 7} {V : Int} {i j k l m n : Col}

theorem Wide.between (g : Wide c R V)
    (a : Edge c V k l) (b : Edge c V m n) (hi : i ∈ core) (hj : j ∈ core)
    (ne : i ≠ j) (ki : k ≤ i) (lj : l ≤ j) (im : i ≤ m) (jn : j ≤ n) :
    Edge c V i j := by
  have := g.desc _ _ ki
  have := g.desc _ _ lj
  have := g.desc _ _ im
  have := g.desc _ _ jn
  have := a.lo
  have := b.hi
  exact ⟨hi,hj,ne,by omega,by omega⟩

set_option maxHeartbeats 20000000 in
theorem Wide.impossible (g : Wide c R V) : False := by
  apply nine_edges
    (e01:=Edge c V 0 1)
    (e02:=Edge c V 0 2)
    (e03:=Edge c V 0 3)
    (e04:=Edge c V 0 4)
    (e12:=Edge c V 1 2)
    (e13:=Edge c V 1 3)
    (e14:=Edge c V 1 4)
    (e23:=Edge c V 2 3)
    (e24:=Edge c V 2 4)
    (e34:=Edge c V 3 4)
  · intro e
    have := e.hi
    have low := g.low
    simp only [mass,core,top,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at this low
    omega
  · intro u v w
    exact g.no_star (i:=0) (j:=1) (k:=2) (l:=3) (m:=4) (by unfold layout; decide) u v w
  · intro h t n
    exact n (g.between (i:=0) (j:=2) h t (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · intro h t n
    exact n (g.between (i:=0) (j:=3) h t (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · intro h t n
    exact n (g.between (i:=0) (j:=3) h t (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · intro h t n
    exact n (g.between (i:=1) (j:=3) h t (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · intro h t n
    exact n (g.between (i:=1) (j:=4) h t (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · intro u v w
    exact g.no_star (i:=1) (j:=2) (k:=3) (l:=4) (m:=0) (by unfold layout; decide) u v w
  · intro u v w
    exact g.no_star (i:=3) (j:=0) (k:=1) (l:=2) (m:=4) (by unfold layout; decide) u.symm v.symm w.symm
  · intro h t n
    exact n (g.between (i:=1) (j:=3) h t (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · intro h t n
    exact n (g.between (i:=2) (j:=3) h t (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · intro h t n
    exact n (g.between (i:=0) (j:=3) h t (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · intro h t n
    exact n (g.between (i:=1) (j:=3) h t (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · intro n01 n03 n21 n23 n41 n43 p02
    exact g.triple_plan (i:=0) (j:=2) (k:=4) (l:=1) (m:=3)
      (by constructor <;> decide) (by unfold layout; decide)
      n01 n03 (fun e => n21 e.symm) n23 (fun e => n41 e.symm) (fun e => n43 e.symm) (fun _ => by decide)
      (fun h => (p02 h).elim (fun u => .inl u) (fun v => v.elim (fun w => .inr (.inl w)) (fun r => .inr (.inr (.inr (.inr r))))))
      (fun _ => .inr (.inr (.inr (.inl rfl))))
      (fun _ => .inr (.inr (.inr (.inl rfl))))
  · intro n02 n03 n12 n13 n42 n43 p01
    exact g.triple_plan (i:=0) (j:=1) (k:=4) (l:=2) (m:=3)
      (by constructor <;> decide) (by unfold layout; decide)
      n02 n03 n12 n13 (fun e => n42 e.symm) (fun e => n43 e.symm) (fun _ => by decide)
      (fun h => (p01 h).elim (fun u => .inl u) (fun v => v.elim (fun w => .inr (.inl w)) (fun r => .inr (.inr (.inr (.inr r))))))
      (fun _ => .inr (.inr (.inr (.inl rfl))))
      (fun _ => .inr (.inr (.inr (.inl rfl))))
  · intro h t n
    exact n (g.between (i:=0) (j:=3) h t (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · intro u v w
    exact g.no_star (i:=0) (j:=2) (k:=3) (l:=4) (m:=1) (by unfold layout; decide) u v w
  · intro n01 n02 n31 n32 n41 n42 p03
    exact g.triple_plan (i:=0) (j:=3) (k:=4) (l:=1) (m:=2)
      (by constructor <;> decide) (by unfold layout; decide)
      n01 n02 (fun e => n31 e.symm) (fun e => n32 e.symm) (fun e => n41 e.symm) (fun e => n42 e.symm) (fun _ => by decide)
      (fun h => (p03 h).elim (fun u => .inl u) (fun v => v.elim (fun w => .inr (.inl w)) (fun r => .inr (.inr (.inr (.inr r))))))
      (fun _ => .inr (.inr (.inr (.inl rfl))))
      (fun _ => .inr (.inr (.inr (.inl rfl))))
  · intro n h t u
    exact g.no_cross (i:=3) (j:=4) (k:=1) (l:=2) (m:=0) (by unfold layout; decide)
      (g.far h.symm u.symm.left (by decide) (g.desc _ _ (by decide)) n) h.symm t.symm u.symm
  · intro h t n
    exact n (g.between (i:=0) (j:=2) h t (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · intro n03 n04 n13 n14 n23 n24 empty p01 p02 p12
    exact g.triple_plan (i:=0) (j:=1) (k:=2) (l:=3) (m:=4)
      (by constructor <;> decide) (by unfold layout; decide)
      n03 n04 n13 n14 n23 n24 (fun h => False.elim (empty h))
      (fun h => (p01 h).elim (fun u => .inl u) (fun v => v.elim (fun w => .inr (.inl w)) (fun r => .inr (.inr (.inr (.inr r))))))
      (fun h => (p02 h).elim (fun u => .inl u) (fun v => v.elim (fun w => .inr (.inl w.symm)) (fun r => .inr (.inr (.inr (.inr r))))))
      (fun h => (p12 h).elim (fun u => .inl u.symm) (fun v => v.elim (fun w => .inr (.inl w.symm)) (fun r => .inr (.inr (.inr (.inr r))))))
  · intro n10 n14 n20 n24 n30 n34 empty p12 p13 p23
    exact g.triple_plan (i:=1) (j:=2) (k:=3) (l:=0) (m:=4)
      (by constructor <;> decide) (by unfold layout; decide)
      (fun e => n10 e.symm) n14 (fun e => n20 e.symm) n24 (fun e => n30 e.symm) n34 (fun h => False.elim (empty h))
      (fun h => (p12 h).elim (fun u => .inl u) (fun v => v.elim (fun w => .inr (.inl w)) (fun r => .inr (.inr (.inr (.inr r))))))
      (fun h => (p13 h).elim (fun u => .inl u) (fun v => v.elim (fun w => .inr (.inl w.symm)) (fun r => .inr (.inr (.inr (.inr r))))))
      (fun h => (p23 h).elim (fun u => .inl u.symm) (fun v => v.elim (fun w => .inr (.inl w.symm)) (fun r => .inr (.inr (.inr (.inr r))))))
  · intro n10 n13 n20 n23 n40 n43 p12
    exact g.triple_plan (i:=1) (j:=2) (k:=4) (l:=0) (m:=3)
      (by constructor <;> decide) (by unfold layout; decide)
      (fun e => n10 e.symm) n13 (fun e => n20 e.symm) n23 (fun e => n40 e.symm) (fun e => n43 e.symm) (fun _ => by decide)
      (fun h => (p12 h).elim (fun u => .inl u) (fun v => v.elim (fun w => .inr (.inl w)) (fun r => .inr (.inr (.inr (.inr r))))))
      (fun _ => .inr (.inr (.inr (.inl rfl))))
      (fun _ => .inr (.inr (.inr (.inl rfl))))
  · intro n20 n21 n30 n31 n40 n41 p23
    exact g.triple_plan (i:=2) (j:=3) (k:=4) (l:=0) (m:=1)
      (by constructor <;> decide) (by unfold layout; decide)
      (fun e => n20 e.symm) (fun e => n21 e.symm) (fun e => n30 e.symm) (fun e => n31 e.symm) (fun e => n40 e.symm) (fun e => n41 e.symm) (fun _ => by decide)
      (fun h => (p23 h).elim (fun u => .inl u) (fun v => v.elim (fun w => .inr (.inl w)) (fun r => .inr (.inr (.inr (.inr r))))))
      (fun _ => .inr (.inr (.inr (.inl rfl))))
      (fun _ => .inr (.inr (.inr (.inl rfl))))
  · intro u v w
    exact g.no_star (i:=4) (j:=0) (k:=1) (l:=2) (m:=3) (by unfold layout; decide) u.symm v.symm w.symm
  · intro n04 n34 n14 n24 u v w
    exact g.chain_plan (i:=0) (j:=3) (k:=1) (l:=2) (m:=4)
      (by constructor <;> decide) (by unfold layout; decide)
      n04 n34 n14 n24 u v.symm w
  · intro n02 n32 n12 n42 u v w
    exact g.chain_plan (i:=0) (j:=3) (k:=1) (l:=4) (m:=2)
      (by constructor <;> decide) (by unfold layout; decide)
      n02 (fun e => n32 e.symm) n12 (fun e => n42 e.symm) u v.symm w
  · intro n10 n30 n20 n40 u v w
    exact g.chain_plan (i:=1) (j:=3) (k:=2) (l:=4) (m:=0)
      (by constructor <;> decide) (by unfold layout; decide)
      (fun e => n10 e.symm) (fun e => n30 e.symm) (fun e => n20 e.symm) (fun e => n40 e.symm) u v.symm w
  · intro n10 n12 n30 n32 n40 n42 p13
    exact g.triple_plan (i:=1) (j:=3) (k:=4) (l:=0) (m:=2)
      (by constructor <;> decide) (by unfold layout; decide)
      (fun e => n10 e.symm) n12 (fun e => n30 e.symm) (fun e => n32 e.symm) (fun e => n40 e.symm) (fun e => n42 e.symm) (fun _ => by decide)
      (fun h => (p13 h).elim (fun u => .inl u) (fun v => v.elim (fun w => .inr (.inl w)) (fun r => .inr (.inr (.inr (.inr r))))))
      (fun _ => .inr (.inr (.inr (.inl rfl))))
      (fun _ => .inr (.inr (.inr (.inl rfl))))
  · intro n h t u
    exact g.no_cross (i:=1) (j:=4) (k:=2) (l:=3) (m:=0) (by unfold layout; decide)
      (g.far h u.symm.left (by decide) (g.desc _ _ (by decide)) n) h t u.symm
  · intro h t n
    exact n (g.between (i:=0) (j:=3) h t (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · intro h t n
    exact n (g.between (i:=1) (j:=2) h t (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · intro n02 n04 n12 n14 n32 n34 empty p01 p03 p13
    exact g.triple_plan (i:=0) (j:=1) (k:=3) (l:=2) (m:=4)
      (by constructor <;> decide) (by unfold layout; decide)
      n02 n04 n12 n14 (fun e => n32 e.symm) n34 (fun h => False.elim (empty h))
      (fun h => (p01 h).elim (fun u => .inl u) (fun v => v.elim (fun w => .inr (.inl w)) (fun r => .inr (.inr (.inr (.inr r))))))
      (fun h => (p03 h).elim (fun u => .inl u) (fun v => v.elim (fun w => .inr (.inl w.symm)) (fun r => .inr (.inr (.inr (.inr r))))))
      (fun h => (p13 h).elim (fun u => .inl u.symm) (fun v => v.elim (fun w => .inr (.inl w.symm)) (fun r => .inr (.inr (.inr (.inr r))))))
  · intro n01 n04 n21 n24 n31 n34 empty p02 p03 p23
    exact g.triple_plan (i:=0) (j:=2) (k:=3) (l:=1) (m:=4)
      (by constructor <;> decide) (by unfold layout; decide)
      n01 n04 (fun e => n21 e.symm) n24 (fun e => n31 e.symm) n34 (fun h => False.elim (empty h))
      (fun h => (p02 h).elim (fun u => .inl u) (fun v => v.elim (fun w => .inr (.inl w)) (fun r => .inr (.inr (.inr (.inr r))))))
      (fun h => (p03 h).elim (fun u => .inl u) (fun v => v.elim (fun w => .inr (.inl w.symm)) (fun r => .inr (.inr (.inr (.inr r))))))
      (fun h => (p23 h).elim (fun u => .inl u.symm) (fun v => v.elim (fun w => .inr (.inl w.symm)) (fun r => .inr (.inr (.inr (.inr r))))))
  · intro n02 n42 n12 n32 u v w
    exact g.chain_plan (i:=0) (j:=4) (k:=1) (l:=3) (m:=2)
      (by constructor <;> decide) (by unfold layout; decide)
      n02 (fun e => n42 e.symm) n12 (fun e => n32 e.symm) u v.symm w
  · intro n01 n41 n21 n31 u v w
    exact g.chain_plan (i:=0) (j:=4) (k:=2) (l:=3) (m:=1)
      (by constructor <;> decide) (by unfold layout; decide)
      n01 (fun e => n41 e.symm) (fun e => n21 e.symm) (fun e => n31 e.symm) u v.symm w
  · intro n14 n24 n04 n34 u v w
    exact g.chain_plan (i:=1) (j:=2) (k:=0) (l:=3) (m:=4)
      (by constructor <;> decide) (by unfold layout; decide)
      n14 n24 n04 n34 u v.symm w
  · intro n13 n23 n03 n43 u v w
    exact g.chain_plan (i:=1) (j:=2) (k:=0) (l:=4) (m:=3)
      (by constructor <;> decide) (by unfold layout; decide)
      n13 n23 n03 (fun e => n43 e.symm) u v.symm w
  · intro n12 n32 n02 n42 u v w
    exact g.chain_plan (i:=1) (j:=3) (k:=0) (l:=4) (m:=2)
      (by constructor <;> decide) (by unfold layout; decide)
      n12 (fun e => n32 e.symm) n02 (fun e => n42 e.symm) u v.symm w
  · intro n12 n42 n02 n32 u v w
    exact g.chain_plan (i:=1) (j:=4) (k:=0) (l:=3) (m:=2)
      (by constructor <;> decide) (by unfold layout; decide)
      n12 (fun e => n42 e.symm) n02 (fun e => n32 e.symm) u v.symm w
  · intro n10 n40 n20 n30 u v w
    exact g.chain_plan (i:=1) (j:=4) (k:=2) (l:=3) (m:=0)
      (by constructor <;> decide) (by unfold layout; decide)
      (fun e => n10 e.symm) (fun e => n40 e.symm) (fun e => n20 e.symm) (fun e => n30 e.symm) u v.symm w
  · intro n20 n30 n10 n40 u v w
    exact g.chain_plan (i:=2) (j:=3) (k:=1) (l:=4) (m:=0)
      (by constructor <;> decide) (by unfold layout; decide)
      (fun e => n20 e.symm) (fun e => n30 e.symm) (fun e => n10 e.symm) (fun e => n40 e.symm) u v.symm w
  · intro n20 n40 n10 n30 u v w
    exact g.chain_plan (i:=2) (j:=4) (k:=1) (l:=3) (m:=0)
      (by constructor <;> decide) (by unfold layout; decide)
      (fun e => n20 e.symm) (fun e => n40 e.symm) (fun e => n10 e.symm) (fun e => n30 e.symm) u v.symm w
  · intro n h t u
    exact g.no_cross (i:=2) (j:=4) (k:=1) (l:=3) (m:=0) (by unfold layout; decide)
      (g.far h.symm u.symm.left (by decide) (g.desc _ _ (by decide)) n) h.symm t u.symm

#print axioms Wide.impossible
end Transfers.SevenTight
