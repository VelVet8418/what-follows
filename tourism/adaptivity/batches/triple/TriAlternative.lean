import TriAdjacent
import TriSparePlay

/-!
# The block for two possible witnesses

The pair W.erase a is common to both triples. Its entries stay fixed,
and the first of a,b to be observed will carry zero.
-/

namespace Transfers.Triple

variable {m R d t : Nat} {c x y z w α : Row m} {u v : Int}
  {E L A W G M Q : List (Fin m)} {p i j a b h k l : Fin m}
variable {B C U D V X Y : List (Fin m)} {g f : Fin m}
variable {P F : List (Fin m)} {S T : List Nat} {q : Nat} {r : Row m}

def enlarged (E A W B : List (Fin m)) (p a : Fin m) :=
  pool p B (a :: ordinary E A W)

namespace Alternative
variable (o : Alternative c R d u v E L W C t p a b)
  (n : Normal c R u v E p L A W α t) (s : Setup c R d u v E p L)
  (roles : Roles A α t B C)
include o n

theorem zero_pass (s : Setup c R d u v E p L)
    (hy : Feasible c R y) (mass : ((W.erase a).map y).sum = reserve c R d u L t)
    (who : h = a ∨ h = b) (zero : y h = 0) :
    AboveN (other c y) 3 v := by
  have miss : h ∉ W.erase a := by
    rcases who with rfl | rfl
    · exact n.wd.not_mem_erase
    · exact fun e => o.bw (List.mem_of_mem_erase e)
  have ok : v + (↑(reserve c R d u L t) : Int) < ↑((h :: W.erase a).map c).sum := by
    rcases who with rfl | rfl
    · rw [← ((List.perm_cons_erase o.aw).map c).sum_nat]
      exact n.eligible s
    · exact o.cap
  refine ⟨_,List.nodup_cons.mpr ⟨miss,n.wd.erase _⟩,
    by rw [List.length_cons,List.length_erase_of_mem o.aw,n.lw],?_⟩
  have eq := sum_other hy (h :: W.erase a)
  rw [List.map_cons (f := y),List.sum_cons,zero,mass] at eq
  omega

include s roles

theorem build (hj : j ∈ L) (za : Agree A z α) :
    Jump.Pool c z p j A B C (a :: ordinary E A W) := by
  apply n.ready s roles hj _ _ _ za
  · exact List.nodup_cons.mpr ⟨fun h => (mem_ordinary.mp h).2.2 o.aw,rest_nd s.nd _⟩
  · intro k hk
    rcases List.mem_cons.mp hk with rfl | h
    · exact n.we o.aw
    · exact (mem_ordinary.mp h).1
  · intro k hk
    rcases List.mem_cons.mp hk with rfl | h
    · exact n.wa o.aw
    · exact (mem_ordinary.mp h).2.1

omit o in
theorem hidden (hj : j ∈ L) (hi : i ∈ W.erase a) : i ∉ j :: enlarged E A W B p a := by
  obtain ⟨ne,hw⟩ := n.wd.mem_erase_iff.mp hi
  exact n.hidden_w s roles hj hw (by simp [ne,hw])

theorem choice (hj : j ∈ L) (za : Agree A z α) : Options (enlarged E A W B p a) a b := by
  have ok := o.build n s roles hj za
  refine ⟨(List.nodup_cons.mp ok.nd).2,by simp [enlarged,pool],?_,
    fun e => o.bw (e ▸ o.aw)⟩
  rcases List.mem_cons.mp o.be with rfl | be
  · simp [enlarged,pool]
  by_cases ba : b ∈ A
  · have bb := (roles.split ba).resolve_right o.bc
    simp [enlarged,pool,bb]
  · simp [enlarged,pool,be,ba,o.bw]

theorem spare (hj : j ∈ L) (hz : Feasible c R z) (cross : Cross c z 3 u p j A t)
    (za : Agree A z α) (zero : z a = 0) (zp : z p = t)
    (values : (S ++ [q]).Perm ((ordinary E A W).map z)) :
    Spare c z t (enlarged E A W B p a) j a b (B.map z) S q := by
  have record := o.build n s roles hj za
  have small (v) (hv : v ∈ S ++ [q]) : v ≤ t := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (values.mem_iff.mp hv)
    exact record.small cross _ (List.mem_cons_of_mem _ hi)
  have high (i) (hi : i ∈ enlarged E A W B p a) :=
    Nat.le_trans n.room (record.room i hi)
  refine ⟨o.choice n s roles hj za,(List.nodup_cons.mp record.nd).1,high,?_,
    fun v hv => small _ (List.mem_append_left _ hv), small _ (by simp),cross.pos,
    cross.small _ (s.lp hj) cross.mj,hz.1 _,?_,?_⟩
  · intro k hk a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact Nat.le_trans (record.bound i hi) (record.room k hk)
  · have count := values.length_eq
    simp only [enlarged,pool,List.length_cons,List.length_map,
      List.length_append,List.length_nil] at count ⊢
    omega
  · have eq := values.sum_nat
    simp only [enlarged,pool,List.map_cons,List.sum_cons,List.map_append,
      List.sum_append,List.sum_nil,zero,zp] at eq ⊢
    omega

end Alternative

#print axioms Alternative.spare

end Transfers.Triple
