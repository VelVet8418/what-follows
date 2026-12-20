# Hilton’s fees grew. What changed inside the totals?

Hilton Worldwide Holdings Inc. reported growth in both U.S. revenue and worldwide franchise and licensing fees. **U.S. franchise and licensing fees could still have fallen** under those totals. A second question has a firmer answer. Restoring one accounting policy lets us infer a **$19 million increase in incentive management fees eliminated on consolidation** in the model below.

Both comparisons use years ended 31 December, in millions of U.S. dollars. Change means FY2025 less FY2024. We chose Hilton for its reconcilable disclosures and the explicit policy in Note 2. This is a worked example selected after reading the reports. For the first calculation, treat published millions as exact and allocate nonnegative whole millions across the two classifications.

## Can both totals grow while their intersection shrinks?

| Consolidated revenue | FY2024 | FY2025 |
|---|---:|---:|
| Franchise and licensing fees | 2,600 | 2,780 |
| Base and other management fees | 369 | 376 |
| Incentive management fees | 290 | 313 |
| Ownership | 1,255 | 1,233 |
| Other revenues | 232 | 252 |
| Cost reimbursement revenues | 6,428 | 7,085 |
| **Total** | **11,174** | **12,039** |
| Of which U.S. | 8,779 | 9,523 |
| Of which all other countries | 2,395 | 2,516 |

Even assigning every dollar outside the U.S. to franchise and licensing fees leaves at least 2,600 − 2,395 = **205** in the U.S. in FY2024. At the other extreme all 2,600 could be in the U.S. The same calculation gives **264 to 2,780** for FY2025. With no restrictions linking years, the change can range from **−2,336 to +2,575**. The checker fills all six rows at both endpoints in both years.

For a strictly positive example, take synthetic U.S. amounts in row order.

| Synthetic U.S. column | Franchise and licensing | Base and other | Incentive | Ownership | Other | Reimbursements |
|---|---:|---:|---:|---:|---:|---:|
| FY2024 | 2,000 | 300 | 200 | 900 | 150 | 5,229 |
| FY2025 | 1,900 | 300 | 200 | 900 | 150 | 6,073 |

Subtract each entry from its worldwide row to get the other country group. Moving 100 or 200 from the final U.S. entry to the first in FY2025 gives a tie or a rise. All totals survive. These examples assume a common geographic allocation of consolidated revenue. The two tables supply no observed U.S. cell for comparison. They measure Hilton revenue, which includes reimbursements, and say little by themselves about guest spending or room demand.

## Why did the segment show 332 in incentive fees while the group showed 313?

The management and franchise segment includes charges to consolidated hotels. The consolidated accounts remove internal fees and deduct amortization of contract acquisition costs. Aligning the three fee rows gives a second table to reconstruct.

| Fee | FY2024 segment − consolidated | FY2025 segment − consolidated |
|---|---:|---:|
| Franchise and licensing | 2,622 − 2,600 = 22 | 2,806 − 2,780 = 26 |
| Base and other management | 427 − 369 = 58 | 437 − 376 = 61 |
| Incentive management | 290 − 290 = 0 | 332 − 313 = 19 |
| **Total deductions** | **3,339 − 3,259 = 80** | **3,575 − 3,469 = 106** |
| Amortization | 50 | 57 |
| Intersegment fees eliminated | 30 | 49 |

The reconciliation also works at group level. Add other revenue and reimbursements to total segment revenue, then subtract both deductions.

~~~text
FY2024    4,594 + 232 + 6,428 − 50 − 30 = 11,174
FY2025    4,808 + 252 + 7,085 − 57 − 49 = 12,039
~~~

Assume each fee gap consists entirely of those two nonnegative deductions, with no offsetting reclassifications. We count eliminated amounts as positive. Set aside the policy, the Note 7 allocation label and the segment footnote markers. The margins allow anywhere from zero to 19 of the FY2025 incentive gap to represent eliminations. For example, synthetic elimination columns in fee order of **(0, 49, 0)** and **(0, 30, 19)** both sum to 49. Subtraction from the three gaps leaves 57 of amortization either way.

Now restore Hilton’s wording from Note 2, under finite-lived intangible assets.

> the amortization of contract acquisition costs is recognized as a reduction to franchise and licensing fees or base and other management fees, depending on the contract type.

Amortization therefore contributes zero to the incentive row. The full 19 is attributable to elimination under this model, versus zero in FY2024. **This is an inference.** Hilton reports the two fee amounts and the accounting policy separately. Even allowing each of the four fee amounts to differ from its display by up to 0.5, nonnegativity gives conservative annual ranges of [0, 1] and [18, 20]. The change remains positive within [17, 20].

| Change in amount eliminated | Margins alone | Restore Note 2 |
|---|---:|---:|
| Incentive management | [0, 19] | [19, 19] |
| Base and other management | [−26, 41] | [−26, 22] |

The base row remains ambiguous. If we additionally assign zero eliminations to the franchise and licensing row, base eliminations are 30 in each year. This extra restriction is consistent with the placement of footnote (1) on the management rows in the FY2025 reconciliation. We keep it separate because the absence of a marker alone need not establish an exact zero.

## Check the reports

An [independent AI-assisted reading](review/REVIEW.md) checks the visible tables and the change in labels. It gives a counterexample to the inference if one allows unobserved adjustments between rows. The [second program](review/check.py) uses the published table headings instead of the XBRL fact IDs.

Hilton’s [annual reports archive](https://ir.hilton.com/sec-filings/annual-reports), accessed 20 December 2026. Links below use printed pages and anchors in the issuer’s Form 10-K HTML. The FY2024 report was filed 6 February 2025 and FY2025 on 11 February 2026.

| Source | FY2024 | FY2025 |
|---|---|---|
| Consolidated statements of operations | [p. 64](https://ir.hilton.com/sec-filings/all-sec-filings/content/0001585689-25-000008/hlt-20241231.htm#f-164) | [p. 60](https://ir.hilton.com/sec-filings/all-sec-filings/content/0001585689-26-000007/hlt-20251231.htm#f-160) |
| Note 2, policy quoted above | [p. 73](https://ir.hilton.com/sec-filings/all-sec-filings/content/0001585689-25-000008/hlt-20241231.htm#f-539) | [p. 69](https://ir.hilton.com/sec-filings/all-sec-filings/content/0001585689-26-000007/hlt-20251231.htm#f-533) |
| Note 7, amortization reducing fee revenue | [p. 83](https://ir.hilton.com/sec-filings/all-sec-filings/content/0001585689-25-000008/hlt-20241231.htm#f-668) | [p. 79](https://ir.hilton.com/sec-filings/all-sec-filings/content/0001585689-26-000007/hlt-20251231.htm#f-657) |
| Business segments, revenue reconciliation and footnote (1) | [Note 19, p. 99](https://ir.hilton.com/sec-filings/all-sec-filings/content/0001585689-25-000008/hlt-20241231.htm#f-1475) | [Note 18, p. 95](https://ir.hilton.com/sec-filings/all-sec-filings/content/0001585689-26-000007/hlt-20251231.htm#f-1455) |
| Total revenues by country | [Note 19, p. 100](https://ir.hilton.com/sec-filings/all-sec-filings/content/0001585689-25-000008/hlt-20241231.htm#f-1571) | [Note 18, p. 96](https://ir.hilton.com/sec-filings/all-sec-filings/content/0001585689-26-000007/hlt-20251231.htm#f-1550) |

We use the FY2025 captions and its comparative column. The original FY2024 statement called the fourth row “Owned and leased hotels” and the sixth “Other revenues from managed and franchised properties.” The amounts match across the two filings. Some XBRL members changed, including the member for all other countries. The checker uses the members specific to each filing.

Run [verify.py](verify.py) with Python 3.10 or newer and [hilton.json](hilton.json) alongside it. The first command checks the margins, synthetic examples and bounds offline. It enumerates possible elimination columns and assigns the residuals to amortization. The second command optionally checks locally saved HTML source from the issuer.

~~~sh
python verify.py
python verify.py hlt-20241231.htm hlt-20251231.htm
~~~

The source check matches 22 numeric facts in the earlier report and 44 in the later report including the FY2024 comparative column. It checks identifiers, issuer, periods, tags, dimensions, USD scale, precision, values and the policy excerpt. The filing presents deductions in parentheses around unsigned numeric facts. The script checks their magnitudes and subtracts them in the reconciliation. It does not authenticate files or automate interpretation of the notes. The source documents and quoted text remain with their respective rights holders.
