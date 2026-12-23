# One ledger per capacity vector · 每组容量只出一道题

[上次重测](REPEAT.md)的 80 道题只来自 33 组不同的容量。把同容量的题合并后，准确率差距的统计证据减弱。这次选 **128 组新容量，各出一道题**。完整向量与尚未查看的子向量都互不重复。剪枝和排序分别开关，得到四种图。每种图换两套字母，合计 **1,024 个不同输入**。

[128 ledgers and exact answers](data/decision-factor.csv) · [Input generator](decision_factor.py) · [Repeat the selection](select_factor.py) · [Offline grader](score_decisions.py)

## Design and primary comparison

The two graph transformations are [pruning](decision_graphs.py) and ordering. Pruning removes dominated internal options and merges identical subgraphs. Ordering renumbers nodes so that children come before their parents. The starting options keep the same positions across all eight versions. No starting option is removed. Map B rotates the letters of A by a nonzero offset specific to the case. All eight graphs give the same exact cost for every first question after decoding the letters.

| Graph | Shuffled | Children first | Internal nodes, one map |
|---|---|---|---:|
| Full | `full_a`, `full_b` | `ordered_a`, `ordered_b` | 8,750 |
| Pruned | `pruned_a`, `pruned_b` | `compact_a`, `compact_b` | 5,250 |

**Primary endpoint fixed before inference.** For each of the four representations, a case passes only when both letter maps yield strict joint correctness. This requires the optimal first column and the exact worst-case cost on both calls. Compare compact against full, on all 128 cases. Report gains and losses, the percentage point difference and the two-sided exact sign calculation on discordant pairs. It assumes independent fair signs under the null. One capacity vector per case reduces one source of dependence. The selection and the service may induce others. No interim stopping by score.

Secondary outcomes include total tokens across the two letter maps per case, counts of length stops, the two depth strata and all four two-map pass rates. Denote the four pass rates by $F,O,P,C$ in the order full, ordered, pruned, compact. Report the differences for pruning $((P-F)+(C-O))/2$, ordering $((O-F)+(C-P))/2$ and interaction $(C-P)-(O-F)$. These are descriptive changes in this workflow. Text lengths and node numbering can change too. Token counts exclude graph construction.

## What the selection makes easy and hard

There are 64 states with six unread entries and optimal depth four, and 64 with seven unread entries and optimal depth five. **Depth is always the number of options minus two.** A shortcut reading only the number of options gets depth right on 128/128. The main challenge is the unique optimal column. Picking the largest remaining capacity, balancing reply counts or minimizing the largest mixed group each finds it on just 6/128, with the deterministic tie-breaking in [the census](decision_bank.py). The service sees the anonymous graph. These ledger-based rules have access to different information.

The initial pool was explored using only exact solvers. The search ranges were widened to obtain enough distinct cases. No model scores were used in selection. Each ledger has eight positive capacities, each at most nine. The public answers fix one or two entries. The solver enumerates 399 to 15,987 compatible first rows per selected case. Each has 15 to 1,495 passing completions.

1. Exclude the 69 full vectors, 174 unread vectors and 237 full or pruned graph signatures at depth at least four from earlier scored cases. A signature ignores letter names, option order and node numbering. It represents recursive branching, without identifying every logically equivalent decision.
2. Process seven unread entries, then six. Use the [deterministic enumeration](select_factor.py) of sorted unread capacities, fixed replies, residual totals and thresholds. A C11 filter tries every threshold pair together. It requires exactly one first question that can win with $n-2$ queries for $n$ unread columns. If fewer queries sufficed, one could prepend any first question and ignore its answer. Unique success therefore implies exact depth $n-2$.
3. For each unread vector the filter tries at most three threshold pairs per eligible total in digest order. It stops at the first qualifying graph or after an eligible near-even split with $|2r-\sum c_{\rm unread}|\le2$ has been tried. The accepted full graph has 16 to 240 internal nodes, decreases strictly in size after pruning and has at most 11,000 characters in each rendered version. Enforce uniqueness of capacities and graph signatures in the resulting panel.
4. Stop once each stratum reaches 64 cases. This took 3,681 unread vectors for depth five and 998 for depth four. A separate [direct Python solver](decision_factor.py) re-enumerates completions and checks the true costs of every question in every representation.

## Inputs and scoring

The SHA-256 of the [input manifest](decision_panel.py) is

~~~text
25e58d3fef83c5144ac4abb7efc9cc03af2acb7a907ee1557106a91cec3ecb28
~~~

Use one user message with the `prompt` field only. Request `glm-4.7`, temperature 0.1, thinking disabled and output limit 16,384. Record the returned identifier. Schedule all conditions in a single deterministic permutation, with four workers. Keep the first completed return for each input, including length stops. Retry only service failures. Score unresolved failures as incorrect and report any missing usage. Retain all 128 cases. Publish derived scores only. A strict success requires a normal stop and one JSON object with exactly a legal letter and an integer depth, matching the [grading rules](DECISIONS.md#score-your-own-run).

~~~sh
python -B decision_factor.py
python -B decision_factor.py --prompts factor.jsonl
python -B score_decisions.py factor full_a responses.jsonl
python -B select_factor.py --jobs 3
~~~

Run from this directory with Python 3.10+ and the standard library. The first command rebuilds the labels and inputs offline. The second writes the questions to a fresh file. The third grades one arm of 128 responses. Only the last command also requires a C11 compiler. It reproduces the selection from scratch.
