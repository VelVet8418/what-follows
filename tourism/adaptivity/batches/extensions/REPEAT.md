# Repeat the same 320 requests · 同一题原样重测

**换两套字母，每套问两遍，四次都答对才算过关。** 在同一批 80 道图题上，完整乱序图通过 47 道，剪枝排序图通过 62 道。后者在每道题上合计使用的 token 都更少。题目只来自 33 组不同的列容量，按容量合并后，准确率差距的统计证据减弱。

[80 questions](data/decision-shift.csv) · [Run 1](data/shift-scores.csv) · [Run 2](data/repeat-scores.csv) · [Offline analysis](check_repeat.py) · [Plan published before run 2](https://github.com/VelVet8418/what-follows/blob/710bbe4c8aac4456213531e41297caaac0cd5f14/tourism/adaptivity/batches/extensions/REPEAT.md)

## What changed on repetition?

| Strict requirement, out of 80 | Full, shuffled | Pruned, children first | Gained | Lost | Two-sided sign calculation |
|---|---:|---:|---:|---:|---:|
| Both maps in run 1 | 60 | 68 | 18 | 10 | 0.18493 |
| Both maps in run 2 | 57 | 72 | 18 | 3 | 0.00149 |
| **Both maps in both runs** | **47** | **62** | **26** | **11** | **0.02007** |

The last row was specified after seeing run 1 and before run 2. There were 36 cases in which both representations passed all four calls, 26 with only compact passing, 11 with only full passing and 7 with neither. The difference was **18.75 percentage points** on the selected cases. At depth four the counts were 45/65 and 51/65. At depth five they were 2/15 and 11/15. These subgroups are descriptive. The runs reuse the same 320 inputs and the same 80 underlying cases.

| Representation | Run 1 tokens | Run 2 tokens | Combined | Length stops | Cases with 0, 1, 2, 3, 4 correct |
|---|---:|---:|---:|---:|---|
| Full | 1,141,686 | 1,126,402 | 2,268,088 | 9/320 | 0, 2, 11, 20, 47 |
| Compact | 636,273 | 648,972 | 1,285,245 | 1/320 | 0, 0, 2, 16, 62 |

Compact used **982,843 fewer tokens (43.3%)**. Summing four calls within each representation gave a reduction on **80/80** cases. These are service-reported token counts. They exclude the computation needed to build the graphs. The second run used the same manifest with a different scheduling order. All 320 calls completed on the first attempt, including five length stops. Requests specified `glm-4.7` and every response identified `glm-5.3-flash`.

| Run 2 | Valid | Column correct | Depth correct | Jointly correct | Length stops | Tokens |
|---|---:|---:|---:|---:|---:|---:|
| Full A | 77 | 73 | 75 | 71/80 | 2 | 566,614 |
| Full B | 75 | 66 | 74 | 65/80 | 3 | 559,788 |
| Compact A | 78 | 74 | 74 | 74/80 | 0 | 316,900 |
| Compact B | 79 | 79 | 78 | 78/80 | 0 | 332,072 |

## How sensitive is the accuracy comparison?

The planned sign calculation assumes independent fair signs on the 37 discordant cases. Several cases can come from a common ledger. As a **post hoc sensitivity check**, sum the signed differences within a group and flip each entire group together. Compare the absolute sum with 15, including equality. Enumerating the distribution by convolution gives the following values.

| Units flipped together | Groups | Nonzero sums | Two-sided tail |
|---|---:|---:|---:|
| Case | 80 | 37 | 0.02007 |
| Same capacities, total and cutoffs | 50 | 28 | 0.02186 |
| Same capacities | 33 | 18 | 0.09099 |

Each alternative assumes independent, sign-symmetric group effects. These assumptions do not follow from how the graphs were selected or how the service sampled outputs. The result depends on the unit of comparison. The runs do not establish a general accuracy advantage or a separate effect of pruning.

## Does keeping the letters improve agreement?

| Representation | Same map | Different map | Cases favoring same | Cases favoring different |
|---|---:|---:|---:|---:|
| Full | 126/160 | 122/160 | 5 | 3 |
| Compact | 142/160 | 142/160 | 1 | 1 |

These compare binary correctness across runs. For full graphs only eight cases contributed to the difference. For compact graphs the two nonzero contributions canceled. A match includes two wrong answers.

## Reproduction

~~~sh
python -B check_repeat.py
~~~

Run in this directory using Python 3.10+ and the standard library. The checker regenerates the input manifest and all answer maps, regrades the valid decoded choices, checks both panels and reproduces the tables. Format validity, model metadata, service usage and the relaxed grade remain observations. No model text is included.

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
