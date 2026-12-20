# Three months for the published table, eleven in the worst case

Did **both** residence groups in Saarland increase the share of their own annual guest-nights spent in their two busiest months from 2024 to 2025? Each group and year may have a different pair of months. The 2024 rows, the 2025 annual totals for domestic and foreign residents and all 12 combined monthly totals for 2025 are given. A question reveals both 2025 entries for one month. All compatible tables of nonnegative integers are allowed.

| Task | Minimum |
|---|---:|
| Choose evidence after seeing the published answers and certify that both shares rose | 3 months |
| Decide yes or no for every compatible table, with a fixed list chosen in advance | 11 months |
| Decide yes or no for every compatible table, choosing the next question from previous answers | 11 months in the worst case |

The last row concerns deterministic rules. This is a masking experiment on a public snapshot. The adversarial answers below are constructed examples.

## The published answers

The highest two-month counts consistent with no increase are 443,043 for domestic residents and 137,871 for foreign residents. These are the 2024 shares multiplied by the respective 2025 annual totals and rounded down. The published domestic counts in June and August sum to 450,757. The foreign counts in July and August sum to 149,521. Those three months certify both increases. The [checker](worst_case.py) gives a compatible counterexample for each of the 298 other sets of at most three months. Thus the shortest set is unique.

## A rule that defeats any ten questions

For the first distinct month asked, answer **69,000** foreign guest-nights. For the next nine distinct months, answer **39,115** each. Repeat the original answer to any repeated question. Each domestic answer equals the published monthly total minus the foreign answer.

Two months remain. Call them J and K, choosing J so that the first month asked and J are not the pair July and August. At most one choice of J is forbidden.

| Completion | Foreign in J | Foreign in K | Foreign two-month peak | Both shares rose? |
|---|---:|---:|---:|---|
| A | 68,871 | 39,113 | 137,871 | No |
| B | 68,872 | 39,112 | 137,872 | Yes |

Both rows of answers sum over the full year to 529,019 foreign guest-nights. Each entry fits its month's total, so subtraction gives nonnegative domestic entries summing to 2,007,241. The two high foreign counts occur in the first month asked and J. In July and August together the foreign count is therefore at most 69,000 + 39,115 = 108,115. The combined July and August total is 579,545, leaving at least 471,430 domestic guest-nights. That exceeds 443,043 in both completions.

The first ten distinct answers are identical in A and B. Any deterministic rule sees the same history and must make the same decision if it stops there. An earlier stop also fails because any shorter history of this form can be extended to ten distinct answers. Eleven months suffice, since the annual totals determine the last month.

## Recheck offline

Run `python -B worst_case.py` with Python 3.10 or later beside [eu27.csv](eu27.csv). The standard-library script checks both completions for all 12 × 55 = 660 choices of the first and the two hidden months. The nine intermediate foreign answers are equal, so their order does not affect feasibility. The worst-case result is a mathematical argument with a Python check. [Saarland.lean](Saarland.lean) covers the published-answer certificates.
