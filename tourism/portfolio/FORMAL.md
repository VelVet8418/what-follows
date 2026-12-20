# Why one answer suffices but a fixed list needs eleven

For Belgium’s Province of Luxembourg (BE34), the question is whether **both** residence groups spent a strictly larger share of their annual guest-nights in their own two busiest months in 2022 than in 2021.

| What must the disclosed months establish? | Minimum number | Lean theorem |
|---|---:|---|
| The published answer is no | 1 | `certificate_minimum` |
| A particular group did not rise | 2 | `individual_minimum` |
| The correct verdict for every feasible table using a list fixed in advance | 11 | `fixed_minimum` |

[Ardennes.lean](Ardennes.lean) proves these results for the [BE34 example](README.md). The one-month certificates are exactly July and August. The fixed-list result concerns all possible answers to a predetermined list. [The separate decision-tree proof](ADAPTIVE.md) shows that choosing later questions in response to earlier answers also requires eleven in the deterministic worst case.

## Counts and strict shares

The inputs are the [Eurostat extract](../eu27.csv) rows for BE34 in 2021 and 2022, covering I551–I553. The 2021 table is fixed. For 2022, each month’s combined count and both annual residence totals are fixed. Every nonnegative integer allocation consistent with them is allowed. Asking for a month reveals both entries because subtracting the foreign count from the combined count gives the domestic count.

| Residence | 2021 two-month peak / annual total | 2022 annual total | Smallest passing count | Observed 2022 peak |
|---|---:|---:|---:|---:|
| Domestic | 780,682 / 1,979,519 | 2,007,322 | 791,647 | 619,834 |
| Foreign | 283,390 / 537,312 | 1,193,169 | 629,304 | 515,285 |

Theorems `reported`, `thresholds` and `strict_shares` check the peaks and convert strict share comparisons to integer thresholds by cross multiplication. The two months must be distinct. They may differ by group and need not be consecutive.

## Why July works

The general lemma `needed` applies when all pairs outside a month fall short of a target T. If every other month has at most U nights, a passing pair must use the compulsory month and take at least T − U there.

Once July’s split is known, domestic guests can have at most 623,186 nights in any pair outside August. Foreign guests can have at most 549,203. The best single-month bounds outside August are 347,313 and 275,873. Passing would require **444,334 domestic plus 353,431 foreign nights** in August, exceeding its 561,714 total by 236,051. Theorems `august_needed` and `july_no` verify the argument. Theorem `august_no` interchanges the months, requiring at least 515,774 domestic and 340,111 foreign nights in July against 573,405 available.

The four foreign rows named `keepJulyD`, `keepJulyF`, `keepAugustD` and `keepAugustF` preserve one published split. They allocate the entire other summer month to the group named by the final letter. Theorem `individually_possible` checks that this group passes and the other fails. With both answers known, `two_reject_both` rules out each rise separately.

Two further completions pass both tests. Relative to the published foreign row, `yesA` changes April, May, July, August, October and November. The row `yesB` changes June through September. Only July and August appear in both sets. Therefore any other single answer is compatible with at least one joint rise. See `alternatives` and `singleton`.

## One construction for every pair of hidden months

Suppose a fixed list omits two different months. Call one the receiver and the other the donor. Orient the pair so July never receives and August never gives. Choose a second peak month j as follows.

* If August receives, take j to be April unless April gives, in which case use May.
* Otherwise take j to be the receiver.

Choose a low month L equal to April unless j is April, then use May. Fill the foreign row as follows.

| Month | Foreign nights before the transfer |
|---|---:|
| August | 549,303 |
| j | 80,000 |
| July and L | 17,933 each |
| Remaining eight months | 66,000 each |

The row sums to 1,193,169. The foreign peak is 629,303, one night short. Domestic guests already pass using July and L. Now move one foreign night from the donor to the receiver and one domestic night in reverse. Exactly one foreign peak month gains a night. Neither July nor L loses a domestic night. Both groups now pass, and all observed answers stay the same.

Theorems `before_no`, `after_yes` and `two_hidden` check this construction. The final omitted split can always be recovered by subtraction from the annual total. Thus `determines_iff` says that a fixed list works exactly when it omits at most one distinct month, even if questions repeat.

## Reproduce

Run from this directory using Lean 4.37.1 and its bundled `Std` library.

~~~sh
lean -j1 -t0 -DwarningAsError=true Ardennes.lean
~~~

The code numbers January through December from 0 to 11. The `#print axioms` checks for the public theorems reported only subsets of Lean’s standard `propext`, `Classical.choice` and `Quot.sound`. The proof includes the BE34 values directly. Source transcription and the wider screen of comparisons remain outside the formal proof.
