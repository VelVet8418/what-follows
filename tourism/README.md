# Which months would you ask for? · 最少再问几个月？

德国萨尔州有两组客源。2025 年，全州最旺两月占全年住宿夜数的比重略降，两组各自的比重都升了。把境内组 6 月的 12,000 夜和境外组 7 月的 12,000 夜对换分组，两个比重就会一起下降。每月合计、各组全年合计却都不变。后一个夏天是构造的反例。

[交互故事](https://velvet8418.github.io/what-follows/) · [逐月原表](../docs/read.html#data) · [跨地区对照](https://velvet8418.github.io/what-follows/atlas.html) · [最小证据实验](https://velvet8418.github.io/what-follows/windows.html) · [聚合研究稿](../docs/assets/aggregate-peaks.pdf) · [提问研究稿](../docs/assets/adaptive-questions.pdf)

A guest staying three nights contributes three guest-nights. For each series separately, sum its two largest monthly counts and divide by its annual total. Months need not be consecutive. DOM and FOR refer to **country of residence**, inside and outside the reporting country.

[Only one August](https://velvet8418.github.io/what-follows/august.html?lang=en) asks the reverse question. One real split can prove a negative answer without establishing which residence group failed. [Open the register](https://velvet8418.github.io/what-follows/records.html?lang=en) to replay any of 1,136 comparisons, including cases requiring no disclosures. See the [portfolio](portfolio/), [sample and annual sensitivity](portfolio/review/REVIEW.md), [fixed-list checks](portfolio/FIXED.md) and [adaptive lower bound](portfolio/ADAPTIVE.md).

## The question changes with what you know

[Move the start of the year](https://velvet8418.github.io/what-follows/calendar.html?lang=en) to compare two aligned twelve-month periods. [The calendar study](calendar/) covers 891 complete three-year spans and explains how the two reference conventions differ. It is a separate sensitivity check on the same extract.

Hide the detailed 2025 cells. Give the observer the 2024 table, all 2025 monthly totals and both annual group totals. Each question reveals the two entries in one month. In this two-group model one number is enough to obtain the other by subtraction. Allow every nonnegative integer table with these margins. Treat published figures as exact at their reported resolution.

| What has to be established? | Information available when choosing | Minimum in Saarland |
|---|---|---|
| At least one share rose, without naming it | Choose evidence from the published answers | One month, July |
| Both shares rose | Choose evidence from the published answers | Three months, June, July and August |
| Did both shares rise? Return the right answer for every possible table | Choose a fixed list before reading the answers | Eleven months |
| The same yes-or-no decision | Choose each next month after seeing earlier answers | Eleven in the deterministic worst case |

The [one-cell argument](one_cell.py) asks what is forced by a single July answer. A table in which neither share rose can have at most 76,189 foreign nights in July. The reported figure is 76,707. The [witnesses](saarland.json) also give two tables in which July stays fixed and either group alone rises. [Lean](Saarland.lean) verifies the cut argument, witnesses and minimality statements for the published answers. The [worst-case argument](WORST_CASE.md) uses a separate construction and an exhaustive finite check of its replies. [An exact classification](CERTIFICATES.md) with [Lean proofs for all subsets](Certificates.lean) and [all deterministic trees](WorstCase.lean) distinguishes the 515 sufficient sets from the 3,581 others and establishes worst-case depth eleven.

- [How many questions can adaptation save?](adaptivity/ADAPTIVITY.md) compares two worst-case costs. [A Lean proof for an infinite family](adaptivity/SEVEN.md) shows that a two-question saving is possible, while even the largest minimum certificate stays at two. [The transfer graph](adaptivity/TRANSFERS.md) characterizes sufficient fixed lists. [The upper bound](adaptivity/FORMAL.md) and [sharpness theorem](adaptivity/SHARPNESS.md) put an exact limit of two on the worst-case saving for two peak months when there are at least seven columns. [A further written argument](adaptivity/SHARP_BOUND.md) and [Lean proofs](adaptivity/general/) treat different peak lengths. [The two-batch question](adaptivity/CHALLENGE.md) compares a fixed list with two lists and a fully adaptive tree.
- [Which whole months certify individual rises?](QUESTIONS.md) includes a general integer algorithm, tests and a JSON input format. It handles any number of groups. The two separate minima for two rows may occur in different tables.
- [A short introduction with synthetic examples](peak.md) explains why adding series can hide a peak. The [working note](../notes/peak/README.md) develops general bounds for divisible tables and several integer cases. Its restrictions matter. In particular, annual totals change in the Saarland example.
- [Sensitivity analysis](sensitivity/README.md) reruns the screen under nine measures. See also the [exact rules](sensitivity/RULES.md), [coverage](sensitivity/coverage.csv), [all reversals](sensitivity/reversals.csv) and [summary](sensitivity/summary.csv).

## Coverage of the empirical screen

Of 1,136 eligible comparisons, 831 had a smaller overall Top-2 share. In 230 of those, at least one residence group rose. This includes **five** in which both rose. Requiring two consecutive months gives three different cases. If all three changes must exceed 0.05 percentage points in their specified directions, none of the original five qualify. This last threshold is an illustration. It has no statistical or regulatory status.

The data cover 2020–2025. An observation in the main screen is a four-character NUTS regional code compared with itself one year later. We start with 249 codes × 5 time slots. We exclude 35 slots with absent rows and 74 more with flags. Each retained comparison has positive annual totals, twelve unflagged nonnegative monthly observations in each series, exact annual reconciliation and monthly additivity of DOM and FOR to TOTAL in both years. There are 245 codes with at least one eligible comparison. Repeated years, shared shocks, changing region codes and reporting practices limit interpretation. Codes are not joined across boundary changes. There is no imputation of confidential or absent values.

The top-level key `origin` in [screen.json](screen.json) gives the main numbers. Keys `23`, `24`, `34` and `45` are separate exploratory comparisons by code prefix and total guest-nights. They rely on the available child rows adding up. They have not been audited as a geographic concordance. None of those rows or the separate PL2 illustration enter the 1,136.

This analysis is retrospective. The examples demonstrate logical possibilities. They do not identify congestion, individual behaviour, the effect of a destination policy, or a population frequency. Work on spatial compensation already documents aggregation effects. See [Viera-González and Hernández-Martín](https://doi.org/10.1007/s10037-025-00251-1) and the [reading notes](../evidence/reading.md). The research challenge is to quantify the minimum additional information needed under explicit assumptions.

## Source and transformations

Source · [Eurostat, TOUR_OCC_NIN2M](https://doi.org/10.2908/TOUR_OCC_NIN2M), [JSON-stat API](https://ec.europa.eu/eurostat/api/dissemination/statistics/1.0/data/tour_occ_nin2m?lang=EN&unit=NR), accessed 20 December 2026. The source reports an update on 20 October 2026. We selected EU27 code prefixes, years 2020 to 2025, annual frequency, category I551–I553, unit NR, months and annual total, for TOTAL, DOM and FOR. The [frozen CSV](eu27.csv) contains 8,703 projected rows, including flags and missing values. Published monthly values, annual sums, and the hypothetical tables in this project have different roles. All ratios, screenings and hypothetical tables are our calculations. Eurostat has no responsibility for these adaptations or conclusions. [Reuse terms](https://ec.europa.eu/eurostat/en/help/copyright-notice).

| Artifact | SHA-256 |
|---|---|
| Retrieved JSON-stat, before projection | `4593a9069ed083f39ae3e35004c97b9f3a118639021ad1eef287104559ea733d` |
| Published UTF-8 CSV, LF endings | `e87aac0a85436e2e1eaee8b8c7f0843c30cbc882a399df4b1bd6ac0c31627712` |

## Reproduce

From the repository root, Python 3.10+ standard library. The first two commands use the frozen table offline.

```sh
python -B tools/check.py --track tourism
python -B tourism/questions.py
```

To obtain a **new** extract from the live API, run `python -B tourism/source.py fresh.csv`. To project a saved response, add `--json response.json`. A revised series can differ. To compare a locally saved original response to the published table, run `python -B tourism/sensitivity/check.py --raw response.json --check`. The source program only creates a new destination.
