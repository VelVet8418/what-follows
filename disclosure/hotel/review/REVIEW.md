# What explains the gap in Hilton’s incentive fees?

Independent AI-assisted source and arithmetic review, 20 December 2026. This is a research note without peer review or an assurance opinion. Amounts are USD millions. Changes compare FY2025 with FY2024.

**The displayed fee gaps imply an increase of 19 in incentive fees eliminated on consolidation, under a specific assumption.** The segment and consolidated incentive lines must cover the same transactions apart from eliminations, or at least any other net adjustments to that line must be unchanged across years. Hilton gives strong support for the interpretation. I found no separate dollar line reporting that split.

## Evidence in the filings

- The [FY2025 segment reconciliation, Note 18, p. 95](https://ir.hilton.com/sec-filings/all-sec-filings/content/0001585689-26-000007/hlt-20251231.htm#f-1455) shows incentive management fees of 332 and 290. The [consolidated statement, p. 60](https://ir.hilton.com/sec-filings/all-sec-filings/content/0001585689-26-000007/hlt-20251231.htm#f-166) shows 313 and 290. Both use the same incentive category in inline XBRL. The segment facts add the management and franchise segment dimension. The gap rises from zero to 19.
- [MD&A, Segment Results, p. 47](https://ir.hilton.com/sec-filings/all-sec-filings/content/0001585689-26-000007/hlt-20251231.htm#i17d54fba036841bc9594da76dd17dc92_73) describes fees “including fees charged to our ownership segment and excluding amortization of contract acquisition costs”. The [Note 2 policy, p. 69](https://ir.hilton.com/sec-filings/all-sec-filings/content/0001585689-26-000007/hlt-20251231.htm#f-533) assigns that amortization to franchise and licensing or base and other management fees. [Note 7, p. 79](https://ir.hilton.com/sec-filings/all-sec-filings/content/0001585689-26-000007/hlt-20251231.htm#f-657) labels the entire 57 and 50 as “Recognized as a reduction of franchise and licensing fees and base and other management fees”.
- Footnote (1) on p. 95 marks both management lines and the intersegment elimination. In the [original FY2024 Note 19, p. 99](https://ir.hilton.com/sec-filings/all-sec-filings/content/0001585689-25-000008/hlt-20241231.htm#f-1475), it marks only the base line and elimination. Neither table marks the franchise line. The markers support the interpretation without specifying amounts. The FY2024 figures agree across filings. [FY2025 Note 2, p. 64](https://ir.hilton.com/sec-filings/all-sec-filings/content/0001585689-26-000007/hlt-20251231.htm#f-523-1) explains the revised ownership and reimbursement captions. Neither the significant policies for those lines nor prior amounts changed. Separately, the original FY2024 Note 19 describes a switch to adjusted EBITDA for reporting segment profit.

## How much work does the assumption do?

In franchise, base and incentive order, the respective gaps are (22, 58, 0) and (26, 61, 19). They sum to amortization plus eliminations of 50 + 30 and 57 + 49. Count deductions as positive. Using just these margins and nonnegative allocations, the incentive elimination increase ranges from 0 to 19. This experiment deliberately sets aside the policy, the Note 7 label and the footnote markers.

Restoring the amortization restriction sets incentive amortization to zero. If those two deductions explain each gap, incentive eliminations rise by 19. Base eliminations can still change by −26 to +22. Assigning zero eliminations to franchise fees in both years would fix base eliminations at 30 each year.

A counterfactual illustrates the limit of aggregate reconciliation. In FY2025, amortization (26, 31, 0), eliminations (0, 39, 10) and a signed adjustment (0, −9, 9) sum to the observed gaps. The adjustment leaves every total unchanged. I found no evidence Hilton made such an adjustment.

Allowing each of the four incentive amounts to differ by up to 0.5 from its display gives annual elimination envelopes of [0, 1] and [18, 20] under the two-deduction model. The change lies within **[17, 20]**. This is a conservative bound.

## Geographic comparison

The [country totals, p. 96](https://ir.hilton.com/sec-filings/all-sec-filings/content/0001585689-26-000007/hlt-20251231.htm#f-1550) and consolidated revenue lines permit U.S. franchise and licensing fees of 205–2,600 and 264–2,780. With nonnegative cells, exact displayed margins, common geographic attribution and no cross-year restrictions, the change spans **−2,336 to +2,575**. I found no direct U.S. fee figure in the filings. The extreme allocations illustrate the information in those margins alone.

[Recompute](check.py) with Python 3.10+ using `python check.py`. For a separate check against both saved issuer HTML files, run `python check.py hlt-20241231.htm hlt-20251231.htm`. The script reads the displayed rows and checks the FY2024 comparison. Accounting interpretation requires reading the notes.
