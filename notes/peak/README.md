# What do aggregate peaks force locally?

**What Follows? project · 20 December 2026**
AI-assisted working note for independent review. No claim of priority. Not peer reviewed.

If a region's busiest two months account for a smaller share of annual nights, must every group see a decline? The opening example gives two opposite histories with the same report. Section 3 gives exact bounds on what the report forces. Section 5 uses published Saarland counts to show how one more observation changes the answer.

## Reading guide

- [Main text](peak.tex) covers divisible mass, unequal period lengths, exact counts, and the fixed-dimension complexity result. A peak uses the busiest periods of each row. They may be nonconsecutive. A share equal to its cap counts as no increase.
- [Appendix B](discrete.tex) treats integer and divisible tables with one or two periods outside the peak. It assumes a known integer baseline, unchanged positive row totals and a nonincreasing aggregate peak. Saarland's group totals changed, so that classification does not apply to the empirical example.
- Appendix C gives a finite-sum statement about admissible constants in interpolation theory. The transportation proof is self-contained apart from standard flow results.
- The [Saarland audit](../../tourism/QUESTIONS.md) explores the distinction between forcing at least one rise and forcing a rise in every named group. The [single-cell check](../../tourism/one_cell.py) includes alternative tables that keep July fixed.

## Build the paper

Run from this directory with pdfLaTeX and a full TeX Live installation. The bibliography is inline. Both source files must be present.

```sh
pdflatex -no-shell-escape -halt-on-error peak.tex
pdflatex -no-shell-escape -halt-on-error peak.tex
```

## Reproduce the checks

Python 3.10 or later suffices. Both programs run offline with the standard library.

```sh
python -B check_peak.py --snapshot ../../tourism/eu27.csv
python -B check_discrete.py
```

Omit `--snapshot ../../tourism/eu27.csv` for synthetic cases alone. Use `python -B check_discrete.py --quick` for a shorter run.

| Check | Coverage |
|---|---|
| [Examples and curves](check_peak.py) | Two-row rational elimination tests 120 weighted profiles and 240 decisions at or just below the proposed signed bound. |
| Reduction | The script compares 192 fixed-seed cases with exhaustive subset selection. For all 111 positive cases it constructs an integer flow and checks both margins and the identities of the increasing rows. |
| Saarland | The optional check reads six rows from the project's [Eurostat extract](../../tourism/eu27.csv). It verifies the changes, integer caps, hypothetical June and July swap, July inequality and two pairs of observed months. |
| [Discrete sorting rules](check_discrete.py) | The full run checks 595,877 parameter sets. It computes integer optima by enumerating row compositions and divisible optima by testing every subset against the general cuts. |

The discrete count treats rows with the same annual total and baseline peak amount as one type. The comparison baseline aligns the rows in decreasing order. Simultaneously permuting the columns preserves all peak amounts, so the enumeration stores sorted column totals. These are finite mathematical checks. They give no frequency estimate for tourism data and do not establish priority or replace proof.

## Source and scope

The empirical illustration uses Eurostat [tour_occ_nin2m](https://ec.europa.eu/eurostat/databrowser/view/tour_occ_nin2m/default/table?lang=en) for Saarland (DEC0), 2024 and 2025, NACE I551–I553, unit NR. It concerns guest-nights grouped by country of residence. The figures were checked on 20 December 2026 and may be revised. The project calculated all changes and hypothetical reallocations. Treating the published counts as exact gives conditional logical conclusions. It does not establish a change in welfare, congestion or statistical significance.
