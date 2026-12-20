# Which disclosures certify both increases?

[Saarland.lean](Saarland.lean) supplies the data and base results.
[Certificates.lean](Certificates.lean) proves the following statement for those data.

A month is disclosed when its 2025 foreign guest-night count equals the published
answer and is given to the observer. The known combined count then fixes its
domestic count. An undisclosed answer may also happen to equal the published
value. A compatible table consists of two nonnegative integer rows, has the
given combined total in every month and has annual row totals of 2,007,241 and
529,019.

For **every** set `S` of disclosed months, every compatible table agreeing with
the disclosures has strict increases in both groups' two-busiest-month shares
from 2024 to 2025 **if and only if** at least one condition holds.

* June, July and August all belong to `S`.
* At most one month is absent from `S`.

This is `Saarland.certifies_iff`. The set is an arbitrary predicate on the
twelve indices, with January at index zero. The result concerns certificates
for the published answers. Other answers can require different evidence.

## Proof

For any row, the two-month peak is the maximum sum at two distinct months.
The pairs may differ by group and year. The old peaks and annual totals are
checked by `publishedPeaks`. Cross multiplication in `domCap` and `forCap`
shows that no increase is equivalent to every pair having sum at most 443,043
for domestic residents or 137,871 for foreign residents, respectively.
`BothRise` negates each of those two bounds.

If all three summer answers are known, the domestic June–August pair totals
450,757 and the foreign July–August pair totals 149,521. Each exceeds its
bound, as proved by `threeEnough`. Alternatively, if at most one month is
hidden, the foreign annual total determines the entire foreign row. The lemma
`oneOmission` proves the cancellation step by induction for rows of any finite
length. The combined totals then determine the domestic row as well.

For necessity, take a hidden summer month and any distinct hidden month. The
two peak pairs in the published table give four different membership patterns.

| Month | In domestic pair | In foreign pair |
|---|---|---|
| June | Yes | No |
| July | No | Yes |
| August | Yes | Yes |
| Any other month | No | No |

The two hidden months therefore differ in at least one column. Orient them as
`a` inside that pair and `b` outside it. Transfer the indicated count in the
chosen row from `a` to `b` and the same count in the other row from `b` to
`a`. This preserves the margins and changes only hidden answers.

| Chosen row | Transfer | Largest possible outsider after transfer | Smallest possible peak member after transfer | New pair sum |
|---|---:|---:|---:|---:|
| Domestic | 7,714 | 201,006 + 7,714 = 208,720 | 221,739 − 7,714 = 214,025 | 443,043 |
| Foreign | 11,650 | 48,007 + 11,650 = 59,657 | 72,814 − 11,650 = 61,164 | 137,871 |

The reverse transfers are feasible since the smallest published foreign
and domestic entries are 21,986 and 96,333. No outsider can displace either
member of the chosen pair. The new peak is exactly the no-increase bound.
The finite lemmas `domesticEdit` and `foreignEdit` check both margins,
the exact new pair sum and the outsider inequalities for every allowed
transfer. The general lemma `cappedByPair` bounds all pairs. Together these
yield the explicit existence result `hiddenCounterexample`.

## Counting the certificates

The following count is a combinatorial consequence of the theorem, calculated
here by hand. Of the 2¹² = 4,096 possible sets, 2⁹ = 512 contain the summer
triple. Three further sets omit exactly one of the three summer months and
contain all eleven other months. Hence **515** sets certify both increases
and 3,581 do not. The unique shortest certificate is the summer triple.
There are four inclusion-minimal certificates, the summer triple and those
three eleven-month sets.

## Verification

Use Lean 4.37.1 with this directory on `LEAN_PATH`. Compile the files in order.

```powershell
$env:LEAN_PATH = (Get-Location).Path
lean -j1 -DwarningAsError=true -t0 -o Saarland.olean Saarland.lean
lean -j1 -DwarningAsError=true -t0 -o Certificates.olean Certificates.lean
lean -j1 -DwarningAsError=true -t0 -o WorstCase.olean WorstCase.lean
```

The printed dependencies of `certifies_iff` are `propext`, `Classical.choice`
and `Quot.sound`. The input counts are assumptions about the source data.
The formal verification starts with their transcription in `Saarland.lean`.

## Appendix. Eleven questions in the worst case

[WorstCase.lean](WorstCase.lean) proves a second result for the same margins.
Here the answers can come from **any** compatible table. A decision rule must
correctly report whether both groups' shares increased. The minimum worst-case
number of questions is **eleven**, even for adaptive deterministic rules.

In `Saarland.WorstCase`, a `Plan n` is a decision tree that can stop with a
Boolean answer or ask a month and choose its next tree as a function of the
foreign count. Every path has length at most `n`. Earlier replies can be
remembered in those functions, and repeats are allowed. The definition
`Correct` requires agreement with `BothRise` on every table satisfying
`Matches`. The theorem `optimal` proves that the explicit plan `eleven` is
correct and every correct plan has budget at least eleven.

### Lower bound

Follow a candidate tree against an oracle that gives 69,000 in the first
month asked, denoted by F, and 39,115 in every other month. A repeated
question receives the original answer. The list of questions on this path
has length at most ten. For an immediate stop we may add a fictitious first
question. In either case there are two different unasked months J and K.
Choose their order so that F and J are not July and August in either order.

Keep the oracle's answers in the other ten months, even if some of them
were never asked. The two completions differ by a single guest-night.

| Completion | F | J | K | Each of nine others | Foreign peak | Both rise? |
|---|---:|---:|---:|---:|---:|---|
| A | 69,000 | 68,871 | 39,113 | 39,115 | 137,871 | No |
| B | 69,000 | 68,872 | 39,112 | 39,115 | 137,872 | Yes |

Both foreign rows total 529,019, and their entries fit each combined month.
Subtraction supplies domestic rows totaling 2,007,241. The two highest foreign
counts are at F and J. At least one of July and August is outside this pair.
The foreign July–August sum is at most 69,000 + 39,115 = 108,115, leaving a
domestic sum of at least 579,545 − 108,115 = 471,430. That forces the domestic
increase in both tables. Only B has a foreign increase.

The theorem `adversary` proves existence of the completions with their exact
foreign peaks for any such list. The path lemma `pathAgrees` proves by tree
induction that matching the answers on the oracle path gives the same output.
Thus the tree returns the same answer on A and B. This contradicts correctness,
as formalized by `tenImpossible`.

### Upper bound

The plan `eleven` asks January through November in fixed order. It fills
December with 529,019 minus the other eleven foreign counts, recovers the
domestic row by subtraction and tests both pair bounds. The proof
`elevenCorrect` verifies the reconstruction and the decision on every compatible
table. This same upper bound therefore applies to fixed and adaptive rules.
The printed dependencies of `optimal` are `propext`, `Classical.choice`
and `Quot.sound`.
