# Which question comes next? · 下一问该查哪列？

**在未参与首轮的 72 道合成题上，原题和一步计数都答对 13 题，预计算决策图答对 69 题。** 每题都要同时选对下一列、报对最坏剩余问数。三种条件分别有 55、57、1 次回复达到长度上限。原题和图条件同时给出有效答案的 15 题里，分别答对 13、15 题。改用图以后多答对的 56 题中，有 54 题原先没有有效答案。图的生成器已经完成了枚举和分支整理，结果比较的是三种工作方式。

[3,695 exact states](data/decisions.csv) · [Scores](data/decision-scores.csv) · [72 held-out states](data/decision-holdout.csv) · [Input generator](decision_panel.py) · [Audit](check_decisions.py)

## One case by hand

With capacities $(16,8,6,4,2,2,1,1)$ and $R=17$, take the largest three entries in each row and require sums of at least 17 and 18. Suppose $x_A=12,x_E=2,x_F=x_G=0$. Of the 16 compatible tables, exactly one passes. Asking D reveals whether its first entry is 3. If it is, the total fixes every other hidden entry at zero. Every other D reply fails. Asking B, C or H first can leave a mixed reply and cost two questions. Look up `000434b4416bb402` in the data.

## Exact census

Use the three [eight-column ledgers](FOUR.md) with $c=(15+z,8,6,4,2,2,1,1)$, $z=0,1,2$, $R=U=17$ and $V=17+z$. All nonnegative integer splits with those public margins are possible. The goal is to minimize the worst number of additional full-column queries, including the next query. A correct answer may name **any** optimal column.

[decision_bank.py](decision_bank.py) enumerates partial replies on one to four columns. Within an equal-capacity block take the first available positions and put their replies in descending order. Keep a state only if both decisions are possible, every unread column can vary, and different first questions have different optimal costs. For each candidate, partition **all** compatible rows by the reply. The cost is one plus the maximum child value. Pure groups have value zero, other groups take the minimum over informative questions.

| States | Unique optimum | Largest unread | Smallest worst group | Smallest worst mixed group |
|---|---:|---:|---:|---:|
| All 3,695 | 2,466 | 2,747 | 2,747 | 3,337 |
| Initial 144 | 81 | 102 | 102 | 126 |
| Held-out 72 | 37 | 21 | 21 | 21 |

These heuristics predict only the column. Ties use the earliest original letter. `balanced` minimizes the largest reply group. `ambiguous` counts only groups containing both decisions, with maximum zero if there are none. Even allowing favorable tie-breaking, **182** census states have no optimal column among the most balanced choices. For `ambiguous` that number is **153**. All three earliest-letter heuristics miss together on **283** states.

Each row lists capacities, first total, inclusive thresholds, the known letters and their first-row replies in corresponding order. `feasible` and `passing` count completions, `depth` gives the exact value, `optimal` names every minimizer and `cost_A` through `cost_H` give the cost of each first choice. Blank costs are known columns. `all_balanced` and `all_ambiguous` include every tied choice.

## Matched experiment · December 23, 2026

For each of the 12 combinations of $z$ and number of known columns, take the first 12 states in ascending order of the SHA-256 based identifier in [the generator](decision_bank.py). The initial panel has 59, 37, 40 and 8 cases of depths 1 through 4. It was also used in earlier exploratory runs. In this comparison the displayed column letters, graph node numbers, option order and request order were permuted deterministically. Each case uses the same letter map in all three conditions.

| Input | Valid | Column | Depth | Both | Both at depth ≥3 | Length stops | Total tokens | Median seconds |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Bare ledger | 104 | 98 | 96 | **95/144** | 15/48 | 33 | 1,228,443 | 77.75 |
| One-step counts | 101 | 98 | 100 | **98/144** | 24/48 | 24 | 1,207,020 | 81.75 |
| Decision graph | 142 | 142 | 141 | **141/144** | 46/48 | 1 | 388,575 | 20.75 |

* `bare` provides the margins, rules and known entries in Chinese. `counts` adds the passing and failing counts for each unresolved next reply. `network` gives an anonymous acyclic decision graph and the minimax recurrence. Solved replies, duplicate successors and uninformative questions have been removed. Every possible root question remains named. Internal duplicate options are merged. A short deterministic solver recovers **all** root costs from the graph alone.
* The API request used `glm-4.7`. The service returned the model identifier `glm-5.3-flash` on all 432 scored responses. One user message, temperature 0.1, thinking disabled in the request, no streaming and the same requested output cap of 16,384 tokens were used for each arm. Token counts are service-reported totals. Times exclude preparation of the decision graph. A resumed run kept completed cases and filled missing responses. Totals cover the scored responses only.
* Strict grading requires a normal stop and a single JSON object with exactly two unique keys. `column` must name an unread position and `depth` must be an integer from one to the number of unread positions. Truncation and invalid output count as errors. Allowing surrounding text around a single well-formed object changes joint scores to 100, 111 and 141. The [score sheet](data/decision-scores.csv) retains per-item flags, excess cost, depth error, tokens and elapsed milliseconds. Blank errors denote invalid outputs. Raw responses are omitted. Offline verification checks arithmetic and the exact oracle. It cannot reparse the original responses or guarantee a rerun returns identical answers.
* On joint correctness, counts gained 24 cases and lost 21 against bare. The graph gained 49 and lost 3. Exact two-sided paired sign calculations give $p=0.766$ and $1.04\times10^{-11}$ respectively under independent, exchangeable discordant signs. These are descriptive diagnostics. The cases share three ledgers and **41** distinct anonymous graph signatures, the largest represented 27 times. Giving each signature equal weight gives **43.0%, 58.5%, 97.0%**. These are selected synthetic tasks. No population inference or general model ranking follows.

## A separate panel fixed before its model run

The [72 further states](data/decision-holdout.csv) use **33** different capacity vectors, all of maximum at most six. Depths 2 through 5 occur 16, 24, 24 and 8 times. Each has at most two optimizing columns. All 72 graph signatures differ from one another and from the original 41. The signature recursively sorts successors and options, preserving root multiplicity and ignoring column letters and node numbers. The two panels can still share subproblems.

The inputs were selected from eight-column settings found by the round search, prioritizing unique optima and then hashed order. Each fixed ledger contributes at most one state per depth. Graph prompts are limited to 11,000 characters. This deliberately difficult panel is a separate stress test. Its primary score is joint correctness over all 72 cases, with the same three conditions and grading rules. The [generator](decision_panel.py) pins both prompt manifests, including the 216 follow-up inputs.

### Results on the 72 new cases

| Input | Valid | Column | Depth | Both | Both at depth ≥3 | Length stops | Total tokens | Median seconds |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Bare ledger | 15 | 13 | 13 | **13/72** | 1/56 | 55 | 1,080,449 | 196.08 |
| One-step counts | 14 | 13 | 14 | **13/72** | 1/56 | 57 | 1,096,001 | 196.22 |
| Decision graph | 71 | 70 | 70 | **69/72** | 53/56 | 1 | 314,976 | 23.55 |

| Exact questions left | Cases | Bare | Counts | Graph |
|---:|---:|---:|---:|---:|
| 2 | 16 | 12 | 12 | 16 |
| 3 | 24 | 1 | 1 | 24 |
| 4 | 24 | 0 | 0 | 22 |
| 5 | 8 | 0 | 0 | 7 |

The [input commitment](https://github.com/VelVet8418/what-follows/commit/fa89691) preceded this run. The 216 scored replies used the same request settings and returned identifier as the initial 432. Two failed requests were retried. Each case and condition contributes one completed response, including length stops. Relaxed joint counts are 14, 13 and 69.

* Compared with bare inputs, counts gained four cases and lost four. The graph gained 56 and lost none against either alternative. For graph versus bare, 54 of the gains came from cases without a valid bare response. Both gave valid outputs on only 15 cases, with 13 and 15 correct. That subset selects on the outcome of the run.
* The graph used **70.8% fewer** service-reported tokens than the bare ledger across the panel. Enumeration and graph construction are additional work. An exact program can solve the resulting graph directly, so these numbers establish no advantage over a deterministic solver.
* The held-out cases have distinct graph signatures, yet they share capacities and subproblems. The sample was selected for difficulty. The dramatic change in truncation matters when interpreting the score. The two panels have different sampling rules and are reported separately.

## A graph-only comparison fixed before scoring

We can shrink these graphs without changing the cost of **any** first question. At an internal node, an option with successor set $Y$ can be deleted if another option has successor set $X\subsetneq Y$. The adversary's maximum over $X$ is no larger. Apply this rule from leaves upward, merge identical option lists, remove duplicates and discard unreachable nodes. Keep every named root option. The [generator](decision_graphs.py) verifies every root cost against the enumeration.

| Representation across 72 cases | Internal nodes | Internal options | Characters, shuffled | Characters, ordered |
|---|---:|---:|---:|---:|
| Full | 1,958 | 5,431 | 66,102 | 61,349 |
| Pruned | 1,092 | 2,411 | 39,429 | 37,327 |

We reuse the 72 states for this follow-up. A fresh letter map per state is shared across all four conditions. **Ordered** numbers the nodes in depth-first postorder, so every referenced child occurs earlier. It uses no oracle values. The other numbering is shuffled deterministically. In both, the order of options and successors is held fixed for a given representation. Numbering can change text length. There are 288 calls planned, with 281 distinct prompt texts. All 72 cases remain in each denominator.

The primary comparison is strict joint accuracy on pruned ordered versus full shuffled graphs. We also report all four arms, paired gains and losses, truncations and service-reported total tokens. The same request parameters and grading rule apply. This comparison isolates graph presentation after exact preprocessing. It does not test whether a model can build the graph. The input manifest is `72044c9653501ab31e19214b5e9454d0607b82f80f3bfcf52d3858e66f2e2234`.

## Run offline

Use Python 3.10+ from this directory. No packages, network or account are needed.

~~~sh
python -B check_decisions.py --full
python -B decision_panel.py --prompts questions.jsonl
python -B decision_graphs.py --prompts graphs.jsonl
~~~

The first command regenerates the full census, checks the two sets of costs and prompt hashes, and recomputes the published comparisons. The other commands write new files containing the exact synthetic user messages for independent runs. Keep the answer CSV separate when testing a solver. [Share a replication](https://github.com/VelVet8418/what-follows/discussions).
