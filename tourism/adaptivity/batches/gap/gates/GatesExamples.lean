import GatesExact

/-!
# Synthetic ledgers with the same number of columns

These instances use the general theorem without any search over rows
or strategies. The caps passed to voteN are strict.
-/

namespace Transfers.Gates.Examples

def nine : Row 9 := fun i => [6,5,5,3,3,2,2,1,1][i.val]'i.isLt

theorem nine_columns :
    Exact nine 11 (voteN nine 3 3 10 11) (List.finRange 9) 5 7 7 :=
  equal_rank_gap (r := 3) (q := 2) (t := 2) (c := nine)
    (by decide) (by decide) (by decide) (List.Perm.refl _) (by decide)

def one : Row 13 := fun i => [7,7,6,6,6,3,3,2,2,2,2,2,1][i.val]'i.isLt
def two : Row 13 := fun i => [7,7,6,6,6,3,3,2,2,2,2,1,1][i.val]'i.isLt
def three : Row 13 := fun i => [7,7,6,6,6,3,3,2,2,2,1,1,1][i.val]'i.isLt

/-- With thirteen columns and fixed thresholds, the loss is one,
two or three queries. The second-row total changes across cases. -/
theorem thirteen_columns :
    Exact one 19 (voteN one 4 4 18 19) (List.finRange 13) 9 10 12 ∧
    Exact two 19 (voteN two 4 4 18 19) (List.finRange 13) 8 10 11 ∧
    Exact three 19 (voteN three 4 4 18 19) (List.finRange 13) 7 10 10 :=
  ⟨equal_rank_gap (r := 4) (q := 5) (t := 1) (c := one)
      (by decide) (by decide) (by decide) (List.Perm.refl _) (by decide),
   equal_rank_gap (r := 4) (q := 4) (t := 2) (c := two)
      (by decide) (by decide) (by decide) (List.Perm.refl _) (by decide),
   equal_rank_gap (r := 4) (q := 3) (t := 3) (c := three)
      (by decide) (by decide) (by decide) (List.Perm.refl _) (by decide)⟩

#print axioms nine_columns
#print axioms thirteen_columns

end Transfers.Gates.Examples
