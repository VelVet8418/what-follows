# Did iPhone net sales fall in Greater China in FY2025?

**Apple says they fell. The two sales tables alone leave all three directions possible.** The distinction matters when a product grows worldwide while a region shrinks overall.

Apple's [FY2025 Form 10-K](https://www.sec.gov/Archives/edgar/data/320193/000032019325000079/aapl-20250927.htm) reports the following values in millions of US dollars. Each fiscal year spans 52 weeks.

| Net sales | FY2024 | FY2025 | Change |
|---|---:|---:|---:|
| iPhone worldwide | 201,183 | 209,586 | +8,403 |
| All categories in Greater China | 66,952 | 64,377 | −2,575 |
| All categories worldwide | 391,035 | 416,161 | +25,126 |
| iPhone in Greater China | Undisclosed in these tables | Undisclosed in these tables | See Item 7 |

Item 7, “Segment Operating Performance,” p. 22, supplies the missing direction.

> Greater China net sales decreased during 2025 compared to 2024 primarily due to lower net sales of iPhone, partially offset by higher net sales of Mac.

For the exercise below, set aside the clause about lower iPhone sales. Restore it at the end to learn the reported direction. **All constructed amounts below are synthetic.** They illustrate what selected pieces of evidence imply. They do not estimate Apple's internal figures or test the truth of management's explanation.

## A second issuer

[Hilton](hotel/) supplies a different test. Applying the classifications in its notes to a nonnegative elimination model reduces 540 possible 2025 fee allocations to 27. The direction of a particular adjustment is then identified under those assumptions. The exercise also checks a geographic margin that remains ambiguous. [Interactive story](https://velvet8418.github.io/what-follows/hotel.html?lang=en) · [Source and wording review](hotel/review/REVIEW.md) · [Formal scope](hotel/FORMAL.md).

## How four cells change the answer

Each year has a five-by-five table. Rows are sales categories and columns are reportable segments. The following four cells are enough to see the difference between the three FY2025 examples. The other 21 cells of FY2025 are identical in all three.

| Synthetic table | iPhone, Americas | iPhone, Greater China | Wearables, Home and Accessories, Americas | Wearables, Home and Accessories, Greater China | Change in Greater China iPhone |
|---|---:|---:|---:|---:|---:|
| FY2024 reference | 85,142 | 36,000 | 15,981 | 6,000 | — |
| FY2025 decrease | 90,007 | 34,000 | 13,786 | 6,550 | −2,000 |
| FY2025 unchanged | 88,007 | 36,000 | 15,786 | 4,550 | 0 |
| FY2025 increase | 87,757 | 36,250 | 16,036 | 4,300 | +250 |

Starting from the unchanged example, move 250 of iPhone net sales from the Americas to Greater China. Move 250 in the opposite direction for Wearables, Home and Accessories. Every row and column total stays fixed. Every cell remains positive. The full examples also satisfy all 12 other directions below and the illustrative 2–6 percentage point test.

## What the evidence supports

Define the change as FY2025 minus FY2024. Model each cell as a nonnegative integer in millions of US dollars. Treat each printed total as exact at that resolution. Each row in this table adds or tightens assumptions.

| Conditions | Smallest change | Largest change | Can the sign vary? |
|---|---:|---:|---|
| Published product and segment totals | −66,952 | +64,377 | Yes |
| Also keep 12 other increases from Item 7 | −66,952 | +8,399 | Yes |
| Also require positive cells and the illustrative 2–6 point test | −4,754 | +498 | Yes |
| Tighten the test to 2–5 points | −4,084 | −146 | No, sales fall |

Each endpoint has a pair of complete tables in [apple.json](apple.json). The calculation proves no feasible change falls outside the bounds. The matching tables show both endpoints are attainable. The bounds describe the stated models. They are neither forecasts nor confidence intervals.

**Totals.** If the iPhone row totals `R`, the Greater China column totals `C` and the whole table totals `N`, their intersection `x` satisfies

```text
max(0, R + C − N) ≤ x ≤ min(R, C).
```

The intersection cannot exceed either total. The sum outside their union is `N − R − C + x`, which must be nonnegative. Subtract the earlier maximum from the later minimum to bound the change below. Reverse the endpoints to bound it above. This is a classical cell-bounding argument. See [Dobra and Fienberg (2001)](https://doi.org/10.3233/SJU-2001-18411).

**Other directions.** Read Item 7 as recording increases in each named category below. The model treats each increase as at least one reporting unit. The four other regions therefore account for at least four of the 8,403 increase in worldwide iPhone sales. Greater China's increase could be at most 8,399.

| Segment | Categories modeled as increasing |
|---|---|
| Americas | iPhone, Services |
| Europe | Services, iPhone, Mac |
| Greater China | Mac |
| Japan | iPhone, Services, iPad |
| Rest of Asia Pacific | iPhone, Services, Mac |

This uses the Mac direction from the quoted sentence. It omits the target direction and any numerical interpretation of “primarily” or “partially offset.” These are selected sign restrictions. An actual increase of less than one million dollars could round away.

**Illustrative share test.** [Note 2, p. 36](https://www.sec.gov/Archives/edgar/data/320193/000032019325000079/aapl-20250927.htm#f-377) says the mix was generally consistent across segments, with a “moderately higher” iPhone share in Greater China. Apple gives no numerical cutoff. For sensitivity analysis, choose the worldwide share of each category as the benchmark in each year. Require Greater China's iPhone share to exceed its worldwide counterpart by 2 to `h` percentage points inclusive, with `h` equal to 6 or 5. Require each of the other 24 shares to be within two points of its own worldwide counterpart. The checker also compares Greater China's iPhone share with the other four regions individually.

For each year, the resulting limits on the target cell follow from

```text
ceil(C × (R/N + 2/100)) ≤ x ≤ floor(C × (R/N + h/100)).
```

With a five-point cap, FY2024 requires at least 35,786 and FY2025 allows at most 35,640. The smallest cap allowing a tie is about **5.22641687 points**. A rise of one unit first becomes possible at about **5.22797022 points**. These thresholds come from substituting 35,786 or 35,787 for the FY2025 target, dividing by 64,377, subtracting 209,586/416,161 and multiplying by 100. The checker constructs full tables that attain both thresholds. The sensitivity to a judgment about the word “moderately” explains the value of the separate statement in Item 7.

## How many extra figures would guarantee the answer?

When only exact non-target cell values are available, a fixed plan that must work for every feasible table pair under the 2–6 point test needs **eight annual amounts or four year-over-year changes**. [The minimum disclosure example](MINIMAL.md) explains both menus and proves why fewer figures can fail. [Disclosure.lean](Disclosure.lean) checks the case bounds and [Minimum.lean](Minimum.lean) checks the two minimum counts.

## Source and scope

- [Note 2, p. 36](https://www.sec.gov/Archives/edgar/data/320193/000032019325000079/aapl-20250927.htm#f-377) gives five sales categories. Services includes amortization of bundled services. Previously deferred sales already appear in total sales.
- [Note 13, p. 47](https://www.sec.gov/Archives/edgar/data/320193/000032019325000079/aapl-20250927.htm#f-1018) gives five operating segments. The Corporate column has no net sales. Greater China includes mainland China, Hong Kong and Taiwan. Europe also covers India, the Middle East and Africa. Geographic sales generally follow customer location and sales through stores in those locations.
- The model assumes both tables partition the same net sales and that a nonnegative allocation across their intersections exists. It excludes exchange-rate adjustments, units shipped, customer demand, costs and changes in product mix below the five disclosed categories. It uses printed million-dollar amounts, with no claim about the exact unrounded ledger.
- [FY2024 Form 10-K](https://www.sec.gov/Archives/edgar/data/320193/000032019324000123/aapl-20240928.htm), pp. 22, 35–36 and 47, gives a related example. The totals alone bound the FY2023-to-FY2024 change between −72,559 and +66,952. Item 7 describes lower iPhone and iPad sales together. FY2023 had 53 weeks.
- [FY2026 Form 10-K](https://www.sec.gov/Archives/edgar/data/320193/000032019326000026/aapl-20260926.htm), pp. 25, 39 and 52, bounds the FY2025-to-FY2026 change between −64,377 and +82,378 from the two tables alone. Item 7 describes higher iPhone and Mac sales. Note 2 adds that Services had a lower share in Greater China in FY2026. The segment note is now Note 14.

## Reproduce the checks

Use Python 3.10 or newer. The [checker](verify.py) uses only the standard library. Run it from this directory.

```sh
python verify.py
```

The offline check reads [apple.json](apple.json), recomputes every margin, checks 19 complete tables and eight annual endpoints, and tests the four sets of bounds, three examples and two thresholds. All comparisons use integers or exact fractions.

For an optional source check, save any of the three original inline XBRL documents linked above as raw HTML files. Pass one or more local paths.

```sh
python verify.py aapl-20240928.htm aapl-20250927.htm aapl-20260926.htm
```

For each supplied report the script checks 22 selected revenue facts against their identifiers, issuer, periods, units, scale, dimensional members and values. It looks for a revenue fact combining the product and business segment axes under the specified US GAAP tag. It also checks the qualitative iPhone share phrase and, for FY2025, the quoted sentence. Interpretation of the prose requires human judgment. This check reads local files without contacting the SEC or authenticating their origin.

The original filings remain with the SEC. The JSON separates transcribed amounts in `annual` from constructed matrices in `synthetic_tables`. The `claims` entries name the two matrices for each endpoint, in chronological order.
