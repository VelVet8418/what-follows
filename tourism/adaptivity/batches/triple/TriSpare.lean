import TriPaid

/-!
# A donor and two special positions

T lists companion values, S the ordinary replies preceding q. The marked
donor supplies z j units at failure. The first special position to be
asked takes zero.
-/

namespace Transfers.Triple

variable {m R d t : Nat} {c x y z w α : Row m} {u v : Int}
  {E L A W G M Q : List (Fin m)} {p i j a b h k l : Fin m}
variable {B C U D V X Y : List (Fin m)} {g f : Fin m}
variable {P F : List (Fin m)} {S T : List Nat} {q : Nat} {r : Row m}

structure Spare (c z : Row m) (t : Nat) (M : List (Fin m)) (j a b : Fin m)
    (T S : List Nat) (q : Nat) : Prop where
  opt : Options M a b
  jm : j ∉ M
  high : ∀ i ∈ M, t + 1 ≤ c i
  fit : ∀ i ∈ M, ∀ n ∈ T, n ≤ c i
  low : ∀ n ∈ S, n ≤ t
  last : q ≤ t
  pos : 0 < z j
  small : z j ≤ t
  bound : z j ≤ c j
  count : M.length = T.length + S.length + 3
  total : ((j :: M).map z).sum = t + z j + T.sum + S.sum + q

structure Deal (c z : Row m) (t : Nat) (M : List (Fin m)) (j a b : Fin m)
    (T : List Nat) (Q : List (Fin m)) (g f : Fin m) (r : Row m) (d : Nat) : Prop where
  perm : (g :: f :: Q).Perm (j :: M)
  inM : g ∈ M
  pos : 0 < d
  low : d ≤ t
  space : d ≤ c f
  total : ((j :: M).map z).sum = t + d + (Q.map r).sum
  vals : ∃ S, (Q.map r).Perm (T ++ S) ∧ ∀ n ∈ S, n ≤ t
  fit : ∀ k ∈ Q, r k ≤ c k
  off : ∀ k, k ∉ j :: M → r k = z k
  zero : ((f = a ∨ f = b) ∧ d = 1) ∨
    (∃ h ∈ Q, (h = a ∨ h = b) ∧ r h = 0)

def quoteDonor (d q : Nat) := if q = 0 then d - 1 else d
def payLast (q : Nat) := if q = 0 then 1 else q

def provisional (z : Row m) (j a b : Fin m) (q : Nat) : Row m := fun k =>
  if k = j then quoteDonor (z j) q else if k = a ∨ k = b then 0 else z k

namespace Spare
variable (o : Spare c z t M j a b T S q)
include o

theorem nd : (j :: M).Nodup := List.nodup_cons.mpr ⟨o.jm,o.opt.nd⟩

theorem balance :
    quoteDonor (z j) q ≤ z j ∧ 0 < payLast q ∧ payLast q ≤ t ∧
      quoteDonor (z j) q + payLast q = z j + q := by
  have := o.pos
  have := o.last
  have := o.small
  by_cases zero : q = 0 <;> simp [quoteDonor,payLast,zero] <;> omega

theorem start :
    ∃ r, Choice M a b (T ++ S ++ [q,t]) (provisional z j a b q) [] r := by
  apply o.opt.start
  rw [List.length_append,List.length_append,o.count]
  rfl

theorem recorded (sub : Q ⊆ j :: M) (sp : h = a ∨ h = b)
    (hist : Replay (M.erase h) (T ++ S ++ [q,t]) (provisional z j a b q) Q r) :
    r h = 0 ∧ r j = quoteDonor (z j) q ∧ (∀ i ∈ Q, r i ≤ c i) ∧
      ∀ i, i ∉ j :: M → r i = z i := by
  have hj : h ≠ j := fun e => o.jm (e ▸ o.opt.member sp)
  have off (k) (hk : k ∉ M.erase h) := hist.written.2 k hk
  have rh : r h = 0 := by rw [off h o.opt.nd.not_mem_erase]; simp [provisional,hj,sp]
  have rj : r j = quoteDonor (z j) q := by
    rw [off j (fun h => o.jm (List.mem_of_mem_erase h))]
    simp [provisional]
  refine ⟨rh,rj,?_,?_⟩
  · intro i hi
    by_cases ij : i = j
    · rw [ij,rj]
      exact Nat.le_trans o.balance.1 o.bound
    by_cases ih : i = h
    · rw [ih,rh]
      exact Nat.zero_le _
    have hm : i ∈ M := (List.mem_cons.mp (sub hi)).resolve_left ij
    have vals := hist.written.1.mem_iff.mp
      (List.mem_map_of_mem (f := r) ((List.mem_erase_of_ne ih).mpr hm))
    rw [List.mem_append,List.mem_append] at vals
    have := o.high i hm
    rcases vals with (hT | hS) | rest
    · exact o.fit i hm _ hT
    · have := o.low _ hS
      omega
    · simp at rest
      have := o.last
      omega
  · intro i hi
    rw [List.mem_cons,not_or] at hi
    have ne : ¬ (i = a ∨ i = b) := fun h => hi.2 (o.opt.member h)
    rw [off i (fun h => hi.2 (List.mem_of_mem_erase h))]
    simp [provisional,hi.1,ne]

end Spare

#print axioms Spare.recorded

end Transfers.Triple
