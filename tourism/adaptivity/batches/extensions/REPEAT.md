# Repeat the same 320 requests · 同一题原样重测

[The first run](SHIFT.md) compares letter maps A and B once each. Did an answer change because the letters changed, or would two presentations of the same prompt also disagree? A second run repeats every message exactly, with a different scheduling order. It uses no new cases and does not provide a new held-out sample.

## Protocol fixed after run 1 and before run 2

Use the same [80 states](data/decision-shift.csv), [generator](decision_shift.py), input manifest, request parameters and first-completed-response rule as in [SHIFT](SHIFT.md). Schedule the four arms together, independently of outcomes. Retain length stops. Retry service failures only and count unresolved cases as incorrect. Publish only derived scores. Record the model identifier supplied by the service and any deviations. We do not assume that repeats are independent or that the backend is unchanged.

The primary endpoint is **strict joint correctness on all four presentations of a case within each representation**, over the same 80 cases. Each representation has two letter maps in each of two runs. A correct item requires both the optimal column and the exact worst-case cost. Compare compact minus full by paired gains and losses on these 80 cases. Report both runs separately, aggregate token counts, truncations and the two-sided exact sign calculation on discordant cases. The conditions combine pruning and node order. This comparison measures a workflow on selected graphs.

## Repetition diagnostic

For each representation define $a_1,b_1,a_2,b_2$ as the four binary strict scores for a case. Compare agreement across runs while preserving the map with agreement across runs while changing it. Count two comparisons per case in each column.

| Same map | Different map |
|---|---|
| $a_1=a_2$ and separately $b_1=b_2$ | $a_1=b_2$ and separately $b_1=a_2$ |

Report both denominators as 160, counting comparisons. These are correlated observations. Also report how many cases have a positive or negative difference. Only cases with unequal scores in **each** run contribute to that difference. Treat the diagnostic descriptively. Agreement includes pairs of mistakes. It cannot isolate a causal effect of naming, sampling, caching or time.
