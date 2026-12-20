# Which fee changes can occur together?

Using only Hilton’s FY2024–FY2025 deduction totals and fee gaps, we find two upper bounds for increases in fees eliminated on consolidation. They are **$41 million** for base and other management fees and **$19 million** for incentive management fees. They cannot both be attained in the same pair of tables. The largest possible sum is $41 million. Restoring Note 2 fixes the incentive increase at $19 million, which leaves at most $22 million for the base increase.

[Hilton.lean](Hilton.lean) proves exactly which pairs can occur. The [case study](README.md) gives the filing links and the policy excerpt. All changes below mean FY2025 less FY2024. Units are millions of U.S. dollars.

## What is assumed

The theorem inputs are the printed figures in the two reports. The main calculation treats them as exact integers. Each of the three segment fee amounts exceeds or equals its consolidated counterpart. We assume the entire difference in each row consists of two nonnegative deductions, with no additional offsetting reclassifications. We record eliminated fees as positive magnitudes.

The rows in each column below are franchise and licensing fees, base and other management fees, and incentive management fees, in that order. Each row must sum to its segment amount less its consolidated amount. The column totals are the two deductions in the published reconciliation. The theorem named `reconciliation` checks the group arithmetic.

## Every annual decomposition

The parameters `f` and `j` are the amounts eliminated from the first and third rows in that year. The parameter `f` may differ across years.

| Year | Allowed integers | Elimination column | Amortization column |
|---|---|---|---|
| FY2024 | 0 ≤ f ≤ 22 | (f, 30 − f, 0) | (22 − f, 28 + f, 0) |
| FY2025 | 0 ≤ f ≤ 26, 0 ≤ j ≤ 19 | (f, 49 − f − j, j) | (26 − f, 12 + f + j, 19 − j) |

The equivalences `all24` and `all25` prove that these formulas cover every permissible table and that every allowed choice works. The tables themselves recover the parameters. For example, setting f = 0 gives FY2025 elimination columns (0, 49, 0) at j = 0 and (0, 30, 19) at j = 19. The theorem `contrasting_examples` checks both and shows that only the second satisfies the policy.

* `Policy` interprets Note 2 as excluding amortization from incentive management fees. The theorems `policy24` and `policy25` leave the first year unchanged and force j = 19 in the second.
* `Extra` adds zero franchise and licensing eliminations in each year. The theorems `extra24` and `extra25` give a unique table per year. This extra condition is a sensitivity assumption.

## Every feasible pair of changes

Write b for the change in base and other management fees eliminated and i for the change in incentive management fees eliminated. The total elimination grew by 49 − 30 = 19. Thus the franchise and licensing change is 19 − b − i, as proved in `balance`.

| Evidence | Complete integer conditions | Theorem |
|---|---|---|
| Fee differences and deduction totals | 0 ≤ i ≤ 19 and −7 ≤ b + i ≤ 41 | `joint` |
| Restore Note 2 | i = 19 and −26 ≤ b ≤ 22 | `joint_policy` |
| Also impose zero franchise eliminations | i = 19 and b = 0 | `joint_extra` |

For any pair on the first line take f in FY2024 equal to max(0, b + i − 19). In FY2025 take f equal to the earlier f plus 19 − b − i, and j equal to i. The formulas above construct both full tables.

Projecting onto each component gives the separate bounds. Under totals alone b ranges from −26 to 41 and i from 0 to 19. The four theorems ending in `_change` for base and incentive fees check the projections before and after restoring the policy.

## How rounding affects the result

The separate theorem `rounding` allows any positive integer scale s in units per million. For example, cent resolution uses s = 100,000,000. Each actual amount can differ from its displayed value by up to half a million inclusive. The four displays are 290 and 290 for FY2024, then 332 and 313 for FY2025.

This theorem assumes that the actual eliminated amount is the segment amount less the consolidated amount and that FY2024 elimination is nonnegative. It proves outer bounds of [0, 1] and [18, 20] for the two years, hence **[17, 20] for the change**. It makes no claim about which endpoint a particular rounding convention allows.

## A separate geographic question

The geography calculation assumes the six consolidated revenue rows can each be split into U.S. and all other countries. The U.S. column determines the other column by subtraction. Both must be nonnegative and match the country totals.

Theorems `us24` and `us25` give all possible integer U.S. franchise and licensing fees, [205, 2,600] and [264, 2,780]. For each candidate x, put all four middle rows in the U.S. and set U.S. cost reimbursement revenue to 6,633 − x in FY2024 or 7,349 − x in FY2025.

For any integer change d in **[−2,336, 2,575]**, take the first year’s value to be max(205, 264 − d) and add d for the second year. The theorem `us_change` verifies both directions of this characterization. The separate `positive_examples` theorem covers every change from −100 through +100 in the case study’s synthetic family, keeping all twelve cells positive in both years.

## Reproduce

Use Lean 4.37.1 with its bundled `Std` library from this directory.

~~~sh
lean -j1 -t0 -DwarningAsError=true Hilton.lean
~~~

Every theorem has a `#print axioms` check. In the verified run, the two concrete arithmetic checks used no axioms. The remaining proofs used only Lean’s standard `propext`, `Classical.choice` and `Quot.sound`.

Lean checks implications of the stated inputs. The separate [Python checker](verify.py) can compare [hilton.json](hilton.json) with locally saved issuer HTML. The figures in the Lean file are written directly, so any change to the source data requires reviewing both representations. Interpreting the accounting policy remains a human judgment.
