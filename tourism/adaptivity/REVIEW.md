# Independent checks of the two-row query bounds

Both proofs passed this review. The sharper statement, for peak lengths
$h_x,h_y\ge2$, bounds the difference between fixed and adaptive worst-case
costs by $\max(h_x,h_y)$. The matching families attain that difference.
This is a mathematical review supplemented by finite tests.

## Reviewed files

The following SHA-256 values identify the exact files checked. The names of
the two proofs refer to the source manuscripts. The script hashes refer to
the standalone checkers run here.

| File | SHA-256 |
|---|---|
| `ADAPTIVITY.md` | `bdb2bdffeb5aac7bffcf94294ee881dac281959924185217e132150c67160210` |
| `SHARP_BOUND.md` | `b19996e2795a526e8895094b98700b97a88d6e352f19341ab066dc9740d0d89a` |
| `verify_queries.py` | `b717887dd57cd60425e655c99cda1ed44cadf1578490cb00b3d7f960d495dfd2` |
| `verify_replies.py` | `1a0adc228bb823c4854133f453cf02129a10d5292c3fd5b98a3aa52488251547` |
| `verify_sharp_replies.py` | `58b47a3fc1dfdd860a2323de1d4608e46b4d155ac333eb9e9de3a788891b5559` |

## Earlier common-rank bound

The statements checked are the bound $F-D\le 2h-2$ for $2\le h<m$,
sharpness for $h=2$, and the certificate claims for the synthetic family.
The mathematical review found no gap in these statements.
For a subsequent proof with potentially different peak lengths in each
row, see the additional checks at the end of this note.

## What must be assumed

Every bounded nonnegative integer allocation of the public first-row total
is allowed. The other row is the known column totals minus that allocation.
One equally priced question returns an exact whole column. The tree is
deterministic. Each of the two peak tests uses its own maximizing set, and
both comparisons are strict. There are no forced zeros inside a positive
column, extra constraints, observational noise or distributional assumptions.
All zero-total columns are removed before forming the transfer graph.

## Proof checks

1. **Fixed lists.** Each fiber of a fixed list is connected by feasible unit
   transfers. An opposite pair in the fiber therefore gives a missed
   decision-changing transfer. Transitivity of nonadjacency uses a positive
   intermediate capacity. An intermediate column with space can receive first.
   A full one of positive capacity can give first.
2. **Long prefixes.** For a missed transfer at the end of the shortest
   sufficient sorted prefix, every witnessing set for a newly passing row
   contains the recipient and omits the donor. The old sum on that set is
   exactly the integer cap. If $s$ is its smallest old entry, every other
   old entry is at most $s$, including the donor's $d\ge1$. In particular
   $s\ge1$. This last inequality makes the all-zero reply list feasible.
3. **Both rows initially fail.** Relabeling both rows and both caps can make
   the recipient's capacity no larger than the donor's. At most one of the
   two free places can then be too small to stand for the donor. The failing
   completion permutes the first row. On the passing side the second-row
   witness needs only a lower bound at the new donor, since its other
   $h-1$ entries are unchanged.
4. **One row initially fails.** The replacement of a second-row witness
   containing the recipient works even under ties. The replacement column
   has at least as much capacity and no more first-row mass. If the donor
   itself belongs to the witness, lowering its first-row value can only help.
   The reply to an early donor question is determined by the already chosen
   list, including the all-zero case.
5. **One extra question.** Equality in the lower bound for $b$ forces $A$
   and $Y$ to be disjoint subsets of $E$. The small companion can occupy
   the first queried candidate slot even when the donor was queried first.
   Here $b\ge2$. In the large-companion branch a transfer after the final
   reply leaves every companion at least $t+1$ and every other entry at
   most $t+1$. Ties at that value preserve the desired upper bound.
   The two modified columns are still hidden.
6. **Quantifiers.** Opposite completions can change as a transcript grows.
   Replies already given stay fixed. At the last ambiguous history each
   completion realizes the entire history, so a deterministic tree cannot
   already have stopped. A shortest certificate instead chooses columns
   after a particular table is known. Its size can depend on the table.

For the family with $q\ge2$, a passing first row has exactly two positive
entries. Enumerating the possible supports and checking the second row leaves
one row of Type I and $q$ of Type II. For two different candidate columns
one may choose either as the occupied one. For the four-capacity column
paired with one candidate, choose a different candidate. This uses $q\ge2$.
All pairs except the two threes together and the two units together have
a decision-changing transfer. The direct adaptive lower bound also covers
the history in which all $q$ candidates are asked first. Thus $F=q+3$,
$D=q+1$, and $\max_x C(x)=2$. The baseline has unchanged row totals and its
aggregate peak is ten, against seven in the current table.

## Two boundary examples

* With $c=(2,1,1,0)$, $R=3$, $h=2$, $u=2$, $v=0$, the first rows
  $(1,1,1,0)$ and $(2,0,1,0)$ give opposite decisions. A retained fourth
  column would be nonadjacent to both endpoints of this edge. The deletion
  of zero columns is essential for the equivalence relation. Such a column
  has a known value and cannot improve either query cost.
* For $h=1$, take $c=(3,2,2,1)$, $R=3$, $u=1$, $v=2$ and call the
  entries $A,B,C,D_0$. The four passing first rows are $0021$, $0120$,
  $0201$ and $0210$. Each pair of columns has a decision-changing transfer,
  so $F=3$. Ask $B$. If $B=1$, check $C=2$. Otherwise check $A=0$.
  This gives $D=2$ since a one-question tree is fixed. The expression
  $2h-2$ would be zero here. The original argument up to the first
  lower bound $D\ge b$ in its second case applies with $A$ there empty
  and $s=t$. It gives $D\ge P-1$ when $P\ge3$ and $D\ge2$, yielding
  the sharp separate bound $F-D\le1$ for $h=1$.

## Run the checks

Each file is standalone and uses only Python 3.10+ standard-library modules.
All three run offline and keep their data in memory.

```sh
python -B verify_queries.py
python -B verify_replies.py
python -B verify_sharp_replies.py
```

The first checker builds truth tables by direct enumeration. For every
question set it identifies rows sharing their answers with an opposite
row. A set works globally when this ambiguous set is empty. A particular
row's shortest certificate is the first size at which some question set
excludes that row from its ambiguous set. A separate recursion on possible
rows minimizes one plus the worst child depth over informative columns.
A monochromatic state has depth zero. None of these cost calculations
uses the transfer graph, the claimed theorem or its adversary.

* The grid has 3 through 8 positive columns and grand total at most 12.
  It covers every positive pair of row totals, every $2\le h<m$ and all
  integer caps up to equivalence of the strict comparisons. A cap just
  below the smallest observed peak and each distinct observed peak
  represent all possibilities. Column permutations are omitted. There
  are 209 capacity multisets, 1,895 margins, 46,294 feasible tables,
  50,044 choices of margins, rank and representative caps, and 12,805
  distinct truth tables counted within margins.
* In the grid, $F-D$ is zero in 49,747 cases and one in 297. There are
  596 cases with $F<P$. One has $c=(3,2,2,2,2,1)$, $R=4$, $h=2$,
  $u=3$, $v=4$, $F=D=4$ and $P=5$.
* A separate calculation compares the graph with direct fixed-list costs
  on all 2,804 Boolean labelings for positive capacities of length 2 through
  5 and total at most 5, including the two extreme first-row totals.

| $q$ | Feasible tables | Passing | $F$ | $D$ | $C=1$ | $C=2$ |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 334 | 3 | 5 | 3 | 331 | 3 |
| 3 | 707 | 4 | 6 | 4 | 702 | 5 |
| 4 | 1,381 | 5 | 7 | 5 | 1,372 | 9 |
| 5 | 2,524 | 6 | 8 | 6 | 2,508 | 16 |

The second checker generates 15 examples each for $h=2$ and $h=3$.
The endpoint pair is in the last two columns, forcing $P=m-1$. Every
distinct query order up to the claimed last ambiguous step is replayed
while filtering **all** feasible tables at each prefix. Both labels must
survive. The 6,772 terminal orders cover 8,130 prefixes including the
empty one for each example. They exercise both initially failing rows,
overlapping witnesses, replacement under ties, the donor inside a witness,
positive and all-zero reply lists, both companion branches, and questions
outside the variable set. Repeats are checked for consistency.

## Extension to different peak lengths

The [second proof draft](SHARP_BOUND.md) reviewed has SHA-256
`830f16c3ff46c64f974c64786fdfe66346963a05a7dc94c5903b8e73ebc91a60`.
The revision with SHA-256
`b19996e2795a526e8895094b98700b97a88d6e352f19341ab066dc9740d0d89a`
clarifies the commitment time and the adjusted reply list in Case II.
It claims $D\le F\le P\le D+p$ for $p=\max(h_x,h_y)$ and
$2\le h_x,h_y<m$, with $F-D=p$ attainable. No substantive gap was
found. The following details are important in applying the proof.

* Minimality of $P$ and the equivalence relation give a flipping pair at
  $P,P+1$. This choice bounds the capacities of every later column by
  the smaller endpoint capacity.
* If the recipient $i$ belongs to every maximum second-row set, every
  alternative outside the chosen set is strictly below $y_i$. The new top
  set can be chosen in the old set plus $j$, retaining all members of $W$.
  The member displaced by $j$ need not be $i$. Keeping all of $W$ makes
  redistribution inside $W$ compatible with both second-row witnesses.
* In Case II with enough mass on both sides, the count of remaining
  positive positions is used **after** $b-1$ queries in $B$. Before that
  commitment, the two original alternatives on $B$ suffice even if all
  other positions have already been queried.
* In the small-capacity branch with nonempty $G$, the choice of $g$ changes
  the two endpoint roles and fixes $i$. The reply list for $B'\cup W_0$
  contains the $|W_0|$ copies of $s_y$ followed by the old second-row
  entries of $G\setminus\{g\}$. This leaves precisely two free positions.
  The extra question is covered by $|U|,|W|\ge\delta+1$.
* When $s_y=1$ and no high-capacity column of $U$ can absorb two units,
  every column of $U\cup\{i\}\cup G$ has capacity $s_x+1$. Permutations
  there preserve the two row multisets simultaneously. A tie outside $X$
  permits the first-row peak to rise after a transfer between two reserved
  values $s_x$. Without such a tie $G$ is empty and the reverse transfer
  from a reserved full column lowers the peak.
* In the matching family with $a=\min(h_x,h_y)<p$, the $p$ columns of
  total $a+1$ can be separated by choosing exactly $a$ of them, including
  one of a prescribed pair and excluding the other. When $a=p$ this
  block is itself a size-$p$ equivalence class. The unit block has size
  $p$ in either case.

The first checker additionally tests the prefix bound $P-D\le p$ throughout
the equal-rank grid and for all ordered unequal ranks on 4 through 8
columns with total at most 12. The unequal-rank grid has 156 capacity
multisets, 1,448 margins, 43,287 feasible tables, 125,078 representative
rank and cap settings, and 10,741 truth tables counted within margins.
Together the grids check 175,122 settings. The two grids share underlying
tables. The second checker replays the **earlier** proof's response rules.

| $h_x$ | $h_y$ | $q$ | Tables | Passing | $F$ | $P$ | $D$ | $\max C$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 3 | 3 | 34,499 | 4 | 7 | 7 | 4 | 3 |
| 2 | 3 | 3 | 2,291 | 6 | 7 | 7 | 4 | 2 |
| 2 | 3 | 4 | 3,996 | 7 | 8 | 8 | 5 | 2 |

The third checker, `verify_sharp_replies.py`, exercises the revised proof.
It generates two complete rows for each terminal question order and checks
the margins, capacities, opposite decisions and identical disclosed values.
For each common question prefix it also checks that replies are independent
of the future order. All 21,584 terminal orders across 11 examples pass,
with 24,853 distinct prefixes including one empty prefix per example.
The examples include both orientations of ranks four and five, a mandatory
recipient retained when another peak member is displaced, the three-column
change of roles for small capacities, concentration that reduces Case II
to Case I, and both alternatives for ties in equal-capacity columns.
Each example checks the claimed lower-bound strategy to its prescribed depth.
Only the first checker computes exact optimal depths.

These tests are finite. The mathematical arguments supply the universal
bounds and the infinite families. The calculations establish no priority
claim or statistical effect in tourism. The synthetic checks do not
independently validate the provenance of the published Saarland data.
