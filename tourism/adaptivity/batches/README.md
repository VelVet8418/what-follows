# Two letters, one extra question · 两封信，最多多问一次

A data provider will answer two lists of questions. Any number of months may be requested in each list. The second list may depend on the first reply. The provider charges by month. How much can the two-list limit cost?

**The largest possible loss is one column from five columns onward, and zero for smaller tables.** For two rows, two peak months in each, known margins, all compatible nonnegative integer tables, positive column and row totals, at least three columns and exact whole-column replies, the [proof manuscript](BATCH_PROOF.md) gives $D\le B_2\le D+1$. Here $D$ is the optimum deterministic sequential cost and $B_2$ the optimum deterministic two-list cost. Both are worst-case numbers of columns. An [infinite family](../CHALLENGE.md#an-infinite-family-where-the-second-batch-is-insufficient) attains the upper bound.

[Try the two letters](https://velvet8418.github.io/what-follows/questions.html?lang=en#batches) · [Lean proof of the upper bound](formal/FORMAL.md) · [Sharpness at every dimension](formal/SHARP.md) · [Choose the two lists without computing D when P ≥ 5](BATCH_PLAN.md) · [Extend the algorithm to every prefix](ONE_REPLY.md) · [Working paper](../../../notes/queries/).

在这个模型里，四列以内分两批不增加成本。从五列起，每种规模都能找到一个例子，让两批策略刚好多问一列。Lean 已核验通用上界与达到上界的例族。构造策略的运行时间见单独的纸笔推导和程序测试。

这份证明稿研究的是两组住宿、每组取最旺两个月。给定行列合计，容许所有相容非负整数表。每问一整列收费一次，回信必须完全准确。相对于每次收到答案再选下一问，只准分两批提交，最优方案的最坏成本最多多一问。有无穷多个例子刚好多一问。

## What happens if three months count?

The one-question result above concerns two peaks per row. With three in each row, the [formal upper bound](triple/FORMAL.md) gives at most two extra questions. [A ten-column example](gap/GAP_TWO.md) needs both. The [broader proof map](../README.md) also covers compact fixed-list examples and constructions for different peak lengths. Earlier working drafts in [extensions](extensions/) preserve what was open at their revision dates.

[Write two letters with six stamps](https://velvet8418.github.io/what-follows/six.html?lang=en) · [Read the research supplement](../../../notes/sharp/) · [Written upper bound at arbitrary ranks](higher/) · [Thirteen columns, ranks 3 and 4](ordered/FORMAL.md)

## What changed

The [original challenge](../CHALLENGE.md) and the first version of the [adaptive questions paper](../../../notes/queries/) asked whether the largest loss was one or two. The proof draft in this directory narrows that interval to one. These are project arguments, with no claim of priority. The proofs assume the stated mathematical model. The results do not estimate the benefit of changing a real reporting procedure.

The main step deals with a tight case of the [ordered prefix bound](../general/). Sort columns from largest total to smallest. Suppose the shortest sufficient prefix has length $p\ge5$ and $D\le p-2$. The proof identifies a pair of columns among the first $p-1$. Omit either member when submitting the other $p-2$ columns. After the reply, a single column suffices, either the omitted one or column $p$. The proof also shows $D=p-2$ in this case. For $D\le2$, two batches can follow the whole tree. For $p\le D+1$, the fixed prefix itself suffices.

## How to challenge the argument

1. Read the [precise model and reply rules](BATCH_PROOF.md), especially Sections 3–4. A legal reply may use the history up to the current question. It cannot depend on later questions.
2. Recompute the examples with the [finite checks](REPLAY.md). The four structural runs cover 1,671 selected parameter settings. The two timing checks examine 841,680 ordered lists on generated examples. These tests exercise different aspects of the proof.
3. Compare the [earlier wording](review/BATCH_PROOF.received.md) with the current text. Two separate AI-assisted readings covered [order and reserve choices](review/orders.md) and [timing and branch quantifiers](review/timing.md). The revised text identifies the particular completion needed in Section 3, records the counting identity in Section 4 and clarifies the number of hidden places in Section 5.
4. Share an earlier source, a missing case or a reproducible counterexample in [the project discussion](https://github.com/VelVet8418/what-follows/discussions/7). Another direction is to give both rows *three* peak months. The proof here does not cover that problem.

### Review scope

AI-assisted mathematical working material, 20 December 2026. The reviews in this folder are project checks conducted in separate AI contexts. They have not been through human peer review. Neither review certifies a priority claim. The finite tests are not proofs over arbitrary integers.

| File | SHA-256 of the UTF-8, LF manuscript |
|---|---|
| Reviewed snapshot | `dc808e9add000ad8468fe8b847071dac834661bdaca033699ef00e9c3b7dfd7b` |
| Revised mathematical argument | `4f8603ec30e6fe6bd420d55ddab8e5c511c6263992fff9fb19c0b380df720521` |
