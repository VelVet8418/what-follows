# When two batches cost two extra queries

What Follows? project · Research supplement v0.1 · 20 Dec 2026

AI-assisted working draft for independent review. No claim of priority. Not peer reviewed.

[Read the paper](../../docs/assets/sharp-queries.pdf) · [TeX source](sharp.tex) · [Independent finite checks](check_sharp.py) · [Earlier paper v0.2](../queries/)

A query reveals one exact column of a two-row integer table with known margins. All feasible tables are allowed. Each row has its own threshold on the sum of its largest entries. For two peaks of length three, limiting a decision tree to one first list and one follow-up costs at most two more questions in the worst case. Examples attain this bound at every size from ten columns on. This answers the question posed in Section 17 of v0.2.

| Synthetic example at ranks 3, 3 | Capacities | First total | Inclusive thresholds | Tree D | Two batches B₂ | Fixed F | Prefix P |
|---|---|---:|---|---:|---:|---:|---:|
| Two extra questions | 6,6,5,5,3,2,2,1,1,1 | 11 | 11, 15 | 5 | 7 | 7 | 7 |
| One last column to choose | 11,11,6,5,4,2,1 | 23 | 23, 14 | 3 | 3 | 6 | 6 |
| Costly prefix order | 5,5,5,2,2,1 | 5 | 5, 14 | 2 | 2 | 2 | 5 |

For equal ranks r ≥ 3, Section 6 gives loss B₂ − D = r − 1 at every size m ≥ 4r − 2. This gives a lower bound on the largest loss for r > 3. The supplement does not determine the smallest dimension with two-batch loss two at rank three.

A separate result concerns the fixed-list saving F − D. It reaches max(h,k) for some instance exactly when m ≥ h + k + 1. This is the minimum dimension for a *fixed-list* saving of that size. The six-column example explains why the distinction between F and P matters.

## Reproduce the draft

Run from this directory with a full TeX Live installation and Python 3.10 or later. The source uses pdfLaTeX, New PX, Helvetica, TikZ and an inline bibliography. All figures are drawn in the source. The document and checker work offline without a repository checkout or external data. The PDF was built with TeX Live 2026.

~~~sh
pdflatex -no-shell-escape -halt-on-error -jobname=sharp-queries sharp.tex
pdflatex -no-shell-escape -halt-on-error -jobname=sharp-queries sharp.tex
pdflatex -no-shell-escape -halt-on-error -jobname=sharp-queries sharp.tex
python -B check_sharp.py
~~~

The program uses only the standard library. It checks every numerical row of Section 13, including the exchanged ranks. The five reported measures are the largest minimum certificate size, D, B₂, F and P. The finite computation uses equality of projected replies directly. It imports no project solver and needs no reduction to unit transfers.

- For ten columns it generates 24,452 feasible rows, finds exactly 13 passing rows, checks the three types and replays Figure 2. The printed tree stops at three queries on 8,670 rows and uses five on 15,782. The formal tree also reads the capacity-two block before rejecting an impossible sum. Both trees have worst cost five.
- For each first list the checker groups passing rows by first replies, then finds the minimum sufficient extension of each group by considering supersets. A reply with no passing completion can reject immediately. Of 1,024 choices of first set, 167 admit worst total seven, 671 need eight, 185 need nine and one costs ten. With column 5 alone first, replies 0 and 3 require total costs seven and five. Replies 1 and 2 immediately fail.
- For sequential queries it computes minimum depth by recursion over every fresh column and compatible answer group. Each passing row carries a flag for whether any failing row agrees on the queried set. This suffices to recognize leaves. Certificates are computed separately for each input by testing projections in order of size.
- For the seven-column example, try the first list 1, 2, 4, 5. Among the two permitted follow-ups, only column 3 works after replies (6,11,0,0) and only column 6 works after (10,11,0,0). Section 12 gives explicit opposite completions. Omitting positions 1 through 5 in turn from the first five gives optimal total costs 6, 6, 5, 5, 5 for the resulting first lists.
- For ranks 4 and 5 at 14 and 18 columns the checker uses a coefficient recurrence for feasible counts. It enumerates every first row with support size at most the rank and compares the passing set with all three proposed types. This checks classification only. It finds 25 and 41 passing rows respectively.

## Proof record

The paper cites the [project at revision 5a8b027a34ca](https://github.com/VelVet8418/what-follows/tree/5a8b027a34ca889b9f685763e90bda9b1f27b476). All formal names below are relative to `Transfers`. Write the inclusive thresholds as U,V. Lean uses `voteN` with integer strict caps U − 1, V − 1. Each question costs one even when repeated. Either batch may be empty.

| Sections | Result and source |
|---|---|
| 3–7 | Direct proofs of the [ten-column case](../../tourism/adaptivity/batches/gap/GAP_TWO.md) and [equal-rank family](../../tourism/adaptivity/batches/gap/EQUAL_RANKS.md). [GapExact.lean](../../tourism/adaptivity/batches/triple/lower/GapExact.lean) contains `Gap.ten_columns`, `Gap.equal_rank_gap` and `Gap.every_dimension`. |
| 8 | The paper invokes [`rank_optima`](../../tourism/adaptivity/general/RankBound.lean) and [`three_peak_boundary`](../../tourism/adaptivity/batches/triple/TriBound.lean) with [`ThreePeakBoundaryPlan.strategy`](../../tourism/adaptivity/batches/triple/TriPlan.lean). [`Gap.sharp_three`](../../tourism/adaptivity/batches/triple/lower/GapSharp.lean) combines the upper bound with the family. [Upper proof guide](../../tourism/adaptivity/batches/triple/FORMAL.md) · [Lower proof guide](../../tourism/adaptivity/batches/triple/lower/FORMAL.md) |
| 9–10 | Direct proof of the compact construction at M = 4. [`compact_matching`](../../tourism/adaptivity/batches/compact/CompactMatch.lean) allows every M ≥ 4 and both rank orders. |
| 11 | The paper invokes [`dimension_gap` and `full_saving_iff`](../../tourism/adaptivity/batches/dimension/formal/DimMain.lean). [Necessity proof](../../tourism/adaptivity/batches/dimension/DIMENSION.md) · [Formal guide](../../tourism/adaptivity/batches/dimension/formal/FORMAL.md) |

For a formal replay use a checkout of that revision with Lean 4.37.1. Run the following from the repository root as described in the [verification guide](../../VERIFY.md).

~~~sh
python -B tools/check.py --track proofs --proofs-only
~~~

The original Lean sources establish statements under their definitions. The paper restates the longer results and gives direct arguments for the example families. The numerical checks, prose and drawings are separate from the Lean development. The [prior-work record](../../evidence/queries/NEIGHBORS.md) identifies the exact passages behind the comparisons with slice symmetries and interval selection, checked by the project on 20 Dec 2026. The literature review is targeted.

AI assistance was used in mathematical development, drafting, proof review, code and typesetting. Credit What Follows? contributors for the manuscript and diagrams under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The checker uses the [project MIT license](../../LICENSE).
