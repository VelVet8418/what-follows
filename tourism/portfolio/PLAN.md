# Retrospective peak decisions, analysis plan

20 December 2026. Written before computing the distribution. This is a secondary analysis of a known project extract and question. No registration or claim of statistical inference.

## Coverage and decision

Use the fixed eu27.csv extract. Retain all directly adjacent calendar years for the same geographic code with complete, nonnegative integer monthly domestic, foreign and total guest-night counts in both years. Require positive group denominators and consistency of annual and monthly sums. Inspect flags, missing cells and discrepancies. Report exclusions and do not impute observations. The expected count is 1,136 comparisons. Investigate differences before reporting. Retain all geographic levels, including overlapping geographies. Do not treat the comparisons as independent observations.

The baseline is known. For each current group, sum the two largest monthly counts, letting each group and year choose its own months. Test strict growth of that sum divided by its annual group total, using integer cross-products. The binary answer is yes exactly when both shares rise. A tie in either group counts as no. Report both answers separately and also identify the two ways in which just one row rises.

## Disclosure experiment

Publish current group totals and monthly sums. A query reveals both counts of one month. All nonnegative integer allocations with the given margins are feasible. Months of zero capacity are already known. C is the minimum number of columns of the actual table whose truthful contents imply its binary answer on every compatible allocation. F is the shortest fixed list deciding the same question on all allocations, before seeing the answers. Compare C and F by answer. Neither quantity estimates collection cost. C assumes hindsight, and selecting a certificate with hindsight may itself convey information.

For yes, seek a compatible completion failing at least one threshold by minimizing each peak separately using balanced allocation subject to capacities. For no, seek one joint completion passing both thresholds. For chosen pairs of months, allocate the remaining requirements to their available columns. Compare their combined demand to the union capacity as well as checking each demand and residual group total. Do not certify no by treating separately attainable maxima as jointly attainable. Record how often a shortest no certificate needs this joint check. Search from smallest disclosures, retaining one witness set and, if practical, the number of shortest sets.

Use the existing fixed-list transfer criterion for F on positive columns, with direct verification of any transfer witnesses. If full F proves expensive, report C first and mark F pending. Validate the negative feasibility criterion by exhaustive small feasible tables, compare positive results against the project's implementation and check C ≤ F ≤ number of positive columns minus one. Preserve the input hash, case-level results, counts by answer and reproducible commands. Keep the analysis offline, standard-library, single process. Document any changes in method below.

### Scope correction before computing answers

The requested cohort is the 1,136 adjacent comparisons with four-character geographic codes (NUTS 2) and no flags in either year. The initial all-level interpretation is superseded for all outcome calculations. A coverage-only inspection found 2,168 adjacent pairs across levels. Of 1,210 four-character pairs, 19 had a missing month and another 55 had flags. The other 1,136 comparisons matched the target before testing any decision. No flags are silently treated as measured counts. Each retained current year has twelve positive aggregate columns. Repeated years and overlapping windows remain relevant.
