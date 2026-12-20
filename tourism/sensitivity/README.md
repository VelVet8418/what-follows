# Do the same places reverse under another definition of peak season?

**The result depends on the question.** In five out of 1,136 comparisons, the share of nights in the two busiest months fell overall and rose for both residence groups. Requiring the two months to be consecutive gives three reversals, all in other comparisons. Holding residence weights at their initial values preserves all five original reversals.

The unit is one reporting code compared with itself in two consecutive years. A code may contribute five comparisons. Adjacent comparisons can share a year. These counts describe a frozen table and provide counterexamples to an inference from totals to groups. They do not estimate a probability for European regions, identify a cause or measure crowding.

## Reproduce offline

From this directory with Python 3.10 or later, run `python check.py --check`. This uses the standard library and [the frozen CSV](../eu27.csv). It recomputes and checks every saved output. Run `python check.py --write my_results` to create a new directory with the five tables. For a different snapshot, add `--csv path/to/file.csv`.

With the original [Eurostat TOUR_OCC_NIN2M](https://doi.org/10.2908/TOUR_OCC_NIN2M) JSON-stat response available locally, run `python check.py --raw path/to/response.json --check`. This optional path decodes the cube in storage order, checks every projected row against the CSV by key, then runs the analysis from the decoded records. A revised release may differ. The archived response used here has update time `2026-10-20T23:00:00+0200`. All 8,703 projected rows matched, including names, missing cells and flags.

| File | SHA-256 on the audited bytes |
| --- | --- |
| EU27 CSV, LF endings | `e87aac0a85436e2e1eaee8b8c7f0843c30cbc882a399df4b1bd6ac0c31627712` |
| Original JSON-stat response | `4593a9069ed083f39ae3e35004c97b9f3a118639021ad1eef287104559ea733d` |

## Definitions and results

[Analysis rules](RULES.md) give the retrospective design. For each year and each series separately, choose its own busiest months. The two largest need not be adjacent. Divide the sum for those months by the series' annual nights. An exact tie in a change fails the strict test. A tie between months at the selection boundary leaves the sum unchanged. TOTAL is the sum of nights for residents of the reporting country (DOM) and residents of other countries (FOR). Residence is measured at country level, including for regional observations.

Every row below scans all 1,136 eligible pairs. The last column counts the original five that also reverse under that row's rule. A reversal requires a decline overall and increases in both groups under the same rule.

| Rule | Total declines | Reversals | In common with Top 2 |
| --- | ---: | ---: | ---: |
| Largest month | 803 | 9 | 1 |
| Two largest months | 831 | 5 | 5 |
| Three largest months | 826 | 11 | 1 |
| Largest consecutive pair, January–February through November–December | 833 | 3 | 0 |
| Two largest monthly daily means | 830 | 7 | 4 |
| Gini of monthly nights | 832 | 2 | 0 |
| Sum of squared monthly shares (HHI) | 845 | 3 | 0 |
| Top 2 with initial residence weights | 836 | 5 | 5 |
| Top 2 with final residence weights | 837 | 6 | 5 |

The daily calculation divides each count by its calendar days, including leap days, then divides the two largest means by the sum of all twelve means. This gives each month equal duration. The Gini sums the absolute differences across all ordered pairs of months and divides by 24 times annual nights. For the weight checks, take the domestic fraction of annual nights in the reference year. In both years combine the two groups' monthly share profiles with that fraction and its complement. Select the two largest months of each combined profile. This permits different peak months across groups. Leipzig in 2023–24 appears only with final weights among the three Top 2 weight specifications.

[All reversals](reversals.csv) lists code, place, years, rule and changes. [The five primary examples](primary.csv) also shows the comparisons that fail under alternative rules. Columns ending in `_x100` multiply exact differences by 100 for display, giving percentage points for shares and index changes times 100 for Gini and HHI. Classification precedes rounding. [Summary](summary.csv) includes the count with at least one group rising among overall declines, including both-group rises. Under Top 2 this is 230 of 831, including the five.

**Example.** In Saarland in 2025 the two largest domestic monthly counts occurred in June and August. Relative to 2024, the domestic Top 2 share rose 0.3843 percentage points. The strongest consecutive two-month share fell 0.6486 points. The overall share fell 0.0433 points under either definition. A statement about a continuous peak season would change the conclusion for this example.

## Coverage and selection

The cube counts nights in tourist accommodation (I551–I553). The [coverage table](coverage.csv) starts with 249 four-character codes by five possible starts in 2020–24. It reports the first exclusion reason, then separate overlapping counts in `any_` columns. Of 1,245 slots, 35 lacked at least one row (Cyprus 1, Netherlands 10, Portugal 24). Another 74 had flags (France 68, Ireland 6), including all 19 slots with missing cells in rows present. All remaining slots passed the numerical checks. There are 245 eligible codes across 27 countries. FRY1, FRY2, FRY3 and FRY5 have no eligible comparison.

This grid spans changes of code. In 2023 NL31 and NL35 have identical monthly records, as do NL33 and NL36. The old and new codes cover different adjacent-year intervals. Several Portuguese codes end in 2022 and others start in 2023. We do not join these codes, sum across them, or claim that code continuity proves constant boundaries. A blank slot in the grid need not signify a missing report from an existing region.

* Allowing estimates (`e`) adds 52 comparisons. Allowing all flags while requiring complete, reconciled data adds 55 relative to the primary screen. Neither adds a reversal. The cube also marks low reliability (`u`) and confidentiality (`|C`). No suppressed values were filled in. With annual reconciliation relaxed, the unflagged monthly screen is unchanged. No otherwise eligible pair failed monthly additivity.
* Requiring five eligible comparisons per code gives 4 reversals in 1,030 comparisons across 206 codes. Alsace drops out because its earlier observations carry flags. This restriction changes the country mix.
* Restricting both years to 2022–25 gives 5 in 713. Restricting both to 2023–25 gives 5 in 479. Both cuts keep the same examples. These are time restrictions and cannot isolate pandemic effects.

## How small are the changes?

Requiring **each** of the three changes to exceed 0.01 percentage points in its required direction retains four cases. Gießen's domestic increase was 0.00834 points. At thresholds of 0.05, 0.10 or 0.25 points none qualify. The smallest absolute change in each reversal is the distance to losing a strict sign when all three changes may vary independently. The exercise supplies no error distribution or confidence interval.

A separate exploratory check asks how many nights would need to move between months to remove a reversal. Each moved night stays in the same year and residence group. Monthly totals are recomputed. **This changes the monthly margins**, unlike a disclosure problem that takes them as known. These are hypothetical edits, with no implication that Eurostat misplaced any nights.

| Pair | Minimum nights moved | One edit attaining it |
| --- | ---: | --- |
| Brabant wallon, 2023–24 | 262 | 2023 DOM, July to June |
| Gießen, 2024–25 | 166 | 2025 DOM, June to May |
| Saarland, 2024–25 | 1,035 | 2024 DOM, July to June |
| Ciudad de Melilla, 2024–25 | 67 | 2024 DOM, June to May |
| Alsace, 2023–24 | 2,037 | 2023 FOR, June to July |

**Why these are minima.** One moved night changes any two-month sum by at most one, hence also their maximum. For a series with annual counts A and B, one move can change the year-to-year share difference by at most 1/min(A,B). Losing its strict sign requires at least the ceiling of the absolute share difference times min(A,B) moves. Take the smallest such bound across the three series. [Verified edits](transfers.csv) attain that bound in every primary case, even with adjacent months. The check recomputes all peaks after every proposed edit. On other inputs a blank witness indicates that only the lower bound has been established.
