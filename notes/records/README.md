# One August, two possible increases

[Read the 12-page note](../../docs/assets/seasonal-evidence.pdf) · [Change an August split](https://velvet8418.github.io/what-follows/august.html?lang=en) · [Inspect the comparisons](https://velvet8418.github.io/what-follows/records.html?lang=en) · [Review or challenge the example](https://github.com/VelVet8418/what-follows/discussions/8)

**为什么能断定“两组没有同时上升”，却说不出哪一组没上升？** 比利时卢森堡省的 2022 年七月明细足够回答前一个问题。只给这份明细，两个客源组仍然各有一张能上升的假想表。两张表却需要同一个八月。要指明一组没有上升，最少需要两个月的真实明细。这里的“上升”指全年住宿夜数中最旺两个月所占的比例严格上升。两组各选自己的月份，可以不相邻。

This English working note studies what an editor could verify from published guest-night totals and a subset of the monthly splits. It fixes the previous full table, both current annual residence totals and the current monthly totals. Each hidden entry is a nonnegative integer. A tie in peak share fails the strict comparison. The 1,136 pairs include every eligible direction of change in the overall series.

The table-specific certificate can be chosen with hindsight. The precommitted list must decide the claim on **every** completion, including hypothetical ones. The difference does not estimate a data-collection saving. The geography screen uses same-code years. Consult the [plan and scope correction](../../tourism/portfolio/PLAN.md) and [coverage, sensitivity and literature notes](../../tourism/portfolio/review/REVIEW.md) before interpreting the frequencies.

## Recheck from the repository root

```sh
python -B notes/records/check_records.py
python -B tools/check.py --track tourism --full
python -B tools/check.py --track tourism --proofs-only
node tests/august.js
node tests/both.js --full
```

* The first command uses Python 3.10+ and the standard library. It checks both CSV digests, the cohort and exclusions, signs, printed distributions and subgroups. It reconstructs the Belgian thresholds, tests allocations at and around the two boundaries and checks all 720 listed one-night transfers. The program reads the underlying counts. It does not parse the typeset text.
* The second command includes the slower recalculation of the [portfolio](../../tourism/portfolio/README.md), [fixed lists](../../tourism/portfolio/FIXED.md), individual attribution costs and checks of the numerical procedures. The first command alone uses the saved minima.
* The third requires Lean 4.37.1. The [Belgian certificate proof](../../tourism/portfolio/FORMAL.md) and [adversarial construction](../../tourism/portfolio/ADAPTIVE.md) apply to the specific numerical instance. These do not certify the Eurostat source or prove the other regions’ summary counts.
* Node 18+ runs the exhibit algorithms. The August test checks all 561,715 integer splits and the adversary. The last command checks all 4,653,056 disclosure sets against the register summaries, including the 81 negative comparisons in which every shortest certificate requires a joint argument.

The underlying [Eurostat extract](../../tourism/eu27.csv) and [portfolio CSV](../../tourism/portfolio/portfolio.csv) are frozen. The register's year is the **ending** year. The browser uses the **starting** year, e.g. `BE34-2021` for 2021 to 2022. The manuscript links to the data and proofs at [be1198e](https://github.com/VelVet8418/what-follows/tree/be1198ee992c555dee09ac64e4abf057f4e0f2de). The paper itself is newer.

## Rebuild the PDF

Run the following command **three times** here, with pdfLaTeX, the New PX fonts, TikZ and the other packages listed in [records.tex](records.tex) installed.

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -jobname=seasonal-evidence records.tex
```

Inspect cross-references, page breaks and the figures before replacing the website copy. A fresh build may have a different timestamp. The published note is v0.1, 20 December 2026. It is AI-assisted work for independent checking, without peer review or a claim of priority. See [permissions and sources](../../NOTICE.md).
