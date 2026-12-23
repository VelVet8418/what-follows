# Does the answer survive a change of letters? · 换个字母还能答对吗？

**80 道新题，每题只有一个最优首问。** 把图的结构和选项位置固定，只替换问题的字母。两次作答都要选对首问并报对最坏成本，才算这一题通过。80 道题产生 320 条输入。两种表示各用两套字母。

[320 derived scores](data/shift-scores.csv) · [Offline checks](check_shift_scores.py) · [Cases and exact costs](data/decision-shift.csv) · [Offline generator](decision_shift.py) · [Earlier panels](DECISIONS.md)

## Observed results

**换两套字母，两次都答对的有多少？** 80 道题中，完整乱序图通过了 60 道，剪枝排序图通过了 68 道。后者在 78 道题上使用的 token 更少。两种表示都已事先算好决策图。这里测的是读图和选首问，结果也会受到抽样波动和输出格式的影响。

| Representation | Both maps correct | One correct | Neither | Depth 4, both | Depth 5, both | Total tokens |
|---|---:|---:|---:|---:|---:|---:|
| Full | 60/80 | 16 | 4 | 54/65 | 6/15 | 1,141,686 |
| Compact | 68/80 | 12 | 0 | 56/65 | 12/15 | 636,273 |

The [inputs and primary comparison](https://github.com/VelVet8418/what-follows/commit/db8e01ea38b05b9567b9cb4e29d8e8b56aa2468d) were published before the run. Compact gained 18 cases and lost 10, a **10 percentage point** difference. Under the assumption of independent fair signs on the 28 discordant cases, the two-sided exact sign calculation gives $p=0.18493$. The cases share source settings. This result establishes neither a reliable accuracy gain nor equivalence. The difference in the small depth-five subset is descriptive. Total token use fell by **505,413 (44.3%)**, counting both calls per case.

| Condition | Valid | Column correct | Depth correct | Jointly correct | Length stops | Tokens |
|---|---:|---:|---:|---:|---:|---:|
| Full A | 78 | 72 | 73 | 70/80 | 1 | 577,871 |
| Full B | 75 | 67 | 70 | 66/80 | 3 | 563,815 |
| Compact A | 78 | 76 | 74 | 74/80 | 1 | 319,759 |
| Compact B | 79 | 75 | 76 | 74/80 | 0 | 316,514 |

The request used `glm-4.7` and every response identified `glm-5.3-flash`. All 320 requests returned on the first attempt, including five length stops. Of the 71 cases with four valid answers, both maps were right on 58 with full and 62 with compact. This excludes some failures and is only a diagnostic. Where both answers were valid within a representation, the decoded column and depth agreed in 61/74 full cases and 68/77 compact cases. A matching pair can be wrong.

## Fixed protocol

The primary outcome for each representation is the number of **cases out of 80** with strict joint success on both letter maps. Count a case once, even if both attempts fail. The primary comparison is compact minus full. Report paired gains, losses and the aggregate token difference. The per-map scores, the number of cases with exactly one success, validity and truncations are secondary. A disagreement could also come from sampling variation. We make one request per presentation and cannot isolate a causal letter effect.

| Representation | Map A | Map B | Internal nodes across 80 cases |
|---|---|---|---:|
| Full graph, shuffled nodes | `full_a` | `full_b` | 3,919 |
| Pruned graph, children first | `compact_a` | `compact_b` | 2,331 |

Each map permutes the original eight column names. Map B rotates every displayed letter of A by the same nonzero offset within a case. The option positions stay fixed. The graph lines are identical between maps. Each case uses the same two maps in both representations. The compact representation combines two changes, so this comparison cannot identify the contribution of either change alone. [Graph reduction](decision_graphs.py) removes dominated internal options and merges equal subgraphs. The generator verifies every root cost on every displayed graph.

## Where the cases come from

1. Start from the [eight-column round witnesses](data/round-witnesses.csv) through maximum capacity 6 and the diagonal witnesses through 8. Exclude every capacity vector in the [previous 72 cases](data/decision-holdout.csv). Retain at most 3,000 passing and 60,000 feasible rows per setting. This leaves 217 settings.
2. In the deterministic order given by the generator, reveal one or two entries and enumerate all remaining decisions with [Game](decision_bank.py). Require a mixed answer, variable unread entries, a unique optimal question and depth at least four. Select graphs with 16 to 420 internal nodes and at most 14,500 characters before relabelling. Keep at most six cases per setting and depth.
3. Exclude the 113 full-graph signatures observed in the earlier panels. Reject repeated full or reduced signatures within this panel. Signatures ignore question names, option order and node numbering. They encode the recursively unfolded choices. All exclusions precede model scoring.

There are **65 depth-four** and **15 depth-five** cases from 50 settings on 33 capacity vectors. Choosing the largest column, the most balanced reply groups or the smallest worst mixed group gets the first question right on **5/80** each. Even favorable tie-breaking for the last two rules leaves 75 misses. These are deliberately difficult cases. Shared ledgers and selection rules limit generalization. A heuristic predicting a column does not predict the depth.

## Inputs and grading

The input manifest for all 320 distinct prompts, computed by [manifest](decision_panel.py), is

~~~text
9e5b0dce4abfd32a459498422e578e3daeef4c93c8fa09c43789108be0e75e15
~~~

Use one user message with only the generated `prompt` field. The settings match the earlier requests, with `glm-4.7`, temperature 0.1, thinking disabled and a 16,384-token output limit. The service may return a different model identifier. Keep the first completed response for each case and arm, including truncations. Retry transport or service errors only. Report unresolved failures and keep them in the denominator. Use [strict grading](score_decisions.py). A normal stop and exactly one JSON object with a valid `column` and integer `depth` are required. Only derived scores are intended for release.

~~~sh
python -B decision_shift.py
python -B decision_shift.py --rebuild
python -B decision_shift.py --prompts shift.jsonl
~~~

The first command solves the 80 states and checks the inputs. The second repeats the selection over all 217 settings. The third also writes the inputs for a replication. The code uses Python 3.10+ and the standard library.

Run `python -B check_shift_scores.py` to regenerate all four inputs for each case, reconstruct the strict scores of valid answers, and recompute all denominators and paired comparisons. To grade another run, see [the response format](DECISIONS.md#score-your-own-run) and run `python -B score_decisions.py shift full_a responses.jsonl`, substituting the desired arm. The public records contain no raw responses. A reader can verify the decoded answers and arithmetic. The validity flags, service metadata and relaxed grades are observations.

[Repeat results and fixed protocol](REPEAT.md) · [320 more scores on these same inputs](data/repeat-scores.csv)
