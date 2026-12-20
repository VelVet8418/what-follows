# Where does the tourism year begin?

In Tirol, the share of nights in the two busiest months **rose 0.5923 percentage points** from 2023 to 2024. Start both years in July and the share **fell 1.3400 points**. Which months entered the two calculations?

| Tirol · AT33 | First peak / nights in window | Second peak / nights in window |
|---|---:|---:|
| January starts | Feb + Aug 2023 · 10,365,113 / 38,439,624 | Feb + Aug 2024 · 10,821,663 / 39,270,166 |
| July starts | Aug 2023 + Feb 2024 · 10,700,857 / 38,735,651 | Aug 2024 + Feb 2025 · 10,405,362 / 39,586,234 |

July replaces six months of each window. The difference could reflect events in those months, changes in the denominator or changes in the peak itself. A rotation of the same twelve numbers would leave the two largest and their share unchanged.

## Comparing like with like

Our [plan](PLAN.md) uses **start years** for the main comparison. Within each code, compare 12 months beginning in month m of year y with the next 12 beginning in m of y+1. Use the same m for every place and series. Repeat for all twelve choices. July 2023–June 2024 versus July 2024–June 2025 is thus compared with calendar 2023 versus 2024.

Of 1,136 eligible calendar-year comparisons, **891 across 244 codes** support all twelve starts. We lose 240 comparisons for 2024 versus 2025 because the extract ends in 2025. Five more lack a required row in the third year. These 245 exclusions are outside the comparison, never classified as changes. We require a full third calendar year for every start, including January.

A sign records whether a share rose, fell or stayed equal. Calculate the peak separately for all nights (TOTAL), residents of the reporting country (DOM) and residents of other countries (FOR). A **reversal** means TOTAL fell while DOM and FOR both rose. A sign changing when the year moves is a different event. Compare exact fractions before rounding.

| On the same 891 comparisons | Any two months | Two consecutive months |
|---|---:|---:|
| January and July agree on TOTAL | 590 | 579 |
| January and July agree on all three signs | 345 | 332 |
| All twelve starts agree on TOTAL | 361 | 328 |
| All twelve starts agree on all three signs | 153 | 121 |
| January reversals | 2 | 0 |
| July reversals | 12 | 7 |
| Reversals in both January and July | 1 | 0 |
| Reversal for at least one start | 36 | 34 |
| Reversal for every start | 0 | 0 |

Brabant wallon (BE31, 2023 versus 2024) is the one January and July overlap for any two months. Alsace (FRF1) also reverses in January, but loses that pattern by July. Across all starts, 21 of the 36 comparisons reverse for exactly one start. The complete [month-by-month table](summary.csv) includes all counts and [the case list](coverage.json) identifies the corresponding start months. Choosing a start after seeing its result changes the question.

## What if the label is the year a season ends?

The same July windows end in 2024 and 2025. Compare them instead with calendar 2024 versus 2025. Over all eligible triples this shifts the January reference one year later. February through December use the same observations as before. The 891 comparisons now exclude 211 calendar pairs at the left endpoint (2020 versus 2021), eight with a missing earlier row and 26 with flags in that earlier year.

Under this convention January retains all five original reversals for any two months. None of the five also reverse in July. Of 891 comparisons, 369 agree on all three signs between January and July, and 219 agree across all twelve starts. The corresponding counts for consecutive months are 365 and 175. The choice of reference matters even when the July data stay fixed.

| Saarland · DEC0 · changes in percentage points | TOTAL | DOM | FOR |
|---|---:|---:|---:|
| Calendar 2024 versus 2025, any two | −0.0433 | +0.3843 | +2.2020 |
| July 2023 and July 2024 starts, any two | +0.1595 | +0.9773 | −0.6279 |
| Calendar 2024 versus 2025, consecutive | −0.0433 | −0.6486 | +2.2020 |
| July 2023 and July 2024 starts, consecutive | +0.0852 | −0.3257 | −0.6279 |

**A separate circular check.** A real 12-month window has eleven consecutive pairs. Inside a July window, December 2023 and January 2024 really are neighbors. Joining December 2023 to January 2023 closes a circle on one year's values. On all 1,136 original comparisons this extra candidate preserves all three signs in 1,133 and leaves two of the original three consecutive-month reversals. The original unrestricted calendar rule gives five. Keep this artificial circle separate from the shifted observations.

## Reproduce or try another place

Use Python 3.10+ with only the standard library. Place the [frozen CSV](../eu27.csv) one directory above this folder, or pass its path with `--csv`. From this folder run the following commands.

~~~sh
python -B windows.py --check
python -B windows.py --show AT33
python -B windows.py --write my_results
~~~

The first compares all three outputs. The second prints a region's rows. The third creates a fresh directory. To design your own check, choose a different winter destination and write down the code, reference years, peak rule and prediction before reading the results. For one group, sum both windows by hand and report the exact peak months, counts and denominators even if your prediction fails.

* [examples.csv](examples.csv) contains all eligible January pairs and all additional starts for Tirol and Saarland. Each row gives two start dates, the two peak dates in each window, the peak numerator and the 12-month denominator. Sign is −1, 0 or 1. Delta is the later share less the earlier share in percentage points. Among tied maxima we print the earliest pair in window order.
* [summary.csv](summary.csv) uses full for the original January screen, start and end for the two alignments. Counts of matching signs and retained reversals use January under the same rule and alignment. The ring row compares with the eleven-pair rule on the full screen.
* [coverage.json](coverage.json) counts distinct code and reference-year pairs. The year after each code in the reversal lists is the first **reference calendar year** under that alignment. The histogram counts how many of the twelve starts produced a reversal for each pair.

## Data and limits

Source · [Eurostat TOUR_OCC_NIN2M](https://doi.org/10.2908/TOUR_OCC_NIN2M), EU27 projection of guest-nights in tourist accommodation (I551–I553, NR), 2020–25. The program requires the frozen CSV with SHA-256 `e87aac0a85436e2e1eaee8b8c7f0843c30cbc882a399df4b1bd6ac0c31627712` after normalizing line endings to LF. Ratios and checks are our calculations. Eurostat has no responsibility for these adaptations or conclusions. [Reuse terms](https://ec.europa.eu/eurostat/en/help/copyright-notice).

Each of 249 four-character codes contributes up to five adjacent calendar-year slots. Every source year must have complete unflagged nonnegative monthly counts in all three series, positive sums matching the annual counts, and exact monthly additivity. Shifted denominators are sums of their own twelve observations. No imputation or joining of codes. Codes may change and a missing slot need not indicate an unreported observation. Overlapping windows reuse months. The comparisons include pandemic years and are descriptive. They cannot isolate a winter effect, estimate a population probability or identify congestion.
