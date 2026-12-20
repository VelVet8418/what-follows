# 哪一步有出处？ · Which step has a source?

2026-12-20 · [12 条双语命题 / 12 bilingual claims](claims.json) · [核读记录 / Reading notes](../review.json) · [补充定位 / Other passages](references.json)

每条记录把外部来源、项目判断和下一次能实际做的检验分开。先读 `known`，再看 `claim` 和 `scope`。复核同一命题用 `falsifier`。改变一个假设再试用 `next`。例如，跨年重算可以揭示自然年切分的影响，却不能推翻按自然年得到的五例反转。

Read `known` for the outside source, then `claim` and `scope` for the project result and assumptions. Use `falsifier` to challenge that result. Use `next` for a replication or extension. For instance, moving the year boundary tests sensitivity. It cannot refute a count explicitly defined for calendar years.

| 编号 / IDs | 已有依据 / Prior evidence | 项目的检验 / Project tests |
|---|---|---|
| T1–T3 | [欧盟指标与空间补偿、流可行性 / Eurostat, spatial compensation, flow feasibility](../reading.md) | [五例与三例 / Five versus three](../../tourism/sensitivity/summary.csv) · [单月界 / Monthly caps](../../tourism/peak.md) · [515 个集合 / 515 sets](../../tourism/CERTIFICATES.md) |
| Q1–Q3 | [布尔串的提问和分轮定义 / Boolean queries and round conventions](../../tourism/adaptivity/CHALLENGE.md#research-context) | [11 问 / 11 questions](../../tourism/WorstCase.lean) · [不同峰长 / Unequal peak lengths](../../tourism/adaptivity/general/RankSharp.lean) · [两批 / Two batches](../../tourism/adaptivity/CHALLENGE.md) |
| D1–D3 | [苹果年报与单元格界 / Apple filing and cell bounds](../reading.md) | [方向与上限 / Sign and caps](../../disclosure/README.md) · [4 或 8 / Four or eight](../../disclosure/MINIMAL.md) |
| F1–F3 | [已有正博尔达分类 / Prior positive Borda proof](../../fairness/sources.md) | [结构与六个顺序 / Structures and six orders](../../fairness/FORMAL.md) · ABCCAB 加分例见下文 / Bonus example below |

## 证据层次 · Evidence and scope

- `sources` 中 T01、M03 等编号指 [review.json](../review.json)。原文链接、版本年份、段落和核读深度分别为 `url`、`year`、`locator`、`level`。其中 `full` 表示核对到全文中相应段落，`abstract` 只据摘要。本表中的 M01 和 M02 属于后者。核读者自拟的问题与作者结论分开。X01–X03 是从项目[提问笔记](../../tourism/adaptivity/CHALLENGE.md#research-context)整理的补充引文，按预印本年份和位置记录，`passage` 表示沿用项目的段落定位。本次未重新联网核读，三项不计入 20 条核读记录。
- Project IDs such as T1 differ from reading IDs such as T01. Follow each source ID to its URL, cited year, passage locator and reading depth. In the [20 selected notes](../reading.md), `full` means the relevant passage was checked in the full text. `abstract` limits the evidence to the abstract, including M01 and M02 here. The reading questions are editorial. X01–X03 have `level: passage` in [references.json](references.json). They reuse preprint locations from project notes, separately from the 20 readings. No online rereading was done for this register.
- 各条顶层 `level` 只标项目命题的依据。`lean` 核验所列假设下的命题，`argument` 是可检查的文字推导，`reproduction` 是冻结样本的复算。T3 的 515 是形式化充要条件的计数推论。D3 形式化的是固定清单。F1 形式化的是两种结构，不含通用计数。`kind` 分为样本观察 `empirical`、条件命题 `theory` 和构造情景 `synthetic`。后两者可使用真实边际。核验不涵盖原始转录、管理层措辞的含义或因果解释。
- Each claim’s own `level` distinguishes Lean verification under assumptions (`lean`), a written argument (`argument`) and a frozen-data calculation (`reproduction`). T3 counts sets from the formal equivalence. D3 formalizes fixed lists. F1 formalizes structures, with general counts argued separately. The `kind` field distinguishes observations (`empirical`), conditional results (`theory`) and constructed scenarios (`synthetic`). The latter two can use real margins. Proofs cannot validate transcriptions, interpretations of management language or causal effects.
- [2,676 条题录与题名抽查](../audit/README.md)只用于发现线索。这里的近邻是本项目已记录的相近来源。任何一个后续问题都可能已有答案。欢迎带上版本、命题、假设对应表和具体页码来更正。
- The [2,676 indexed IDs and title checks](../audit/README.md) supply leads only. Each comparison is limited to sources recorded by this project. A next question may already have an answer. Report an earlier result with its version, precise statement, assumptions and page.

- X04–X06 来自另一次[最接近工作的定向检索](../queries/NEIGHBORS.md)，分别核对交换不变性、切片函数的相关坐标和不确定性探索的查询模型。它们列在补充表里，不加入 20 条核读记录或题名抽样的分母。
- X04–X06 come from a [separate targeted search](../queries/NEIGHBORS.md). These passages distinguish existing slice results from the grouped-count interpretation, and an earlier query benchmark from the present comparison. They do not change the denominator for the title sample or the 20 selected readings.

## F3 · 加分门槛 / A bonus with infimum zero

这是项目对 F02 笔记问题的一条推论。ABCCAB 每人两半各取一件。从 0 起，A、B、C 的两次轮次和分别为 4、6、5，符合[正博尔达分类](../../fairness/FORMAL.md)。现在按共同排名从好到差给物品编号 1 到 6。只把 B 第一名的分值从 6 加到 6+δ，δ > 0。诚实取物顺序不变。B 拿到第 2、6 件，得 5+1=6 分。A 拿到第 1、5 件。从 A 处删掉第 5 件后，B 仍认为第 1 件值 6+δ，故违反 EFX。实数增幅不存在最小正值。若限正整数，最小增幅为 1。

This project deduction answers the F02 reading question for one order. ABCCAB picks each agent once per half. Its zero-based turn sums 4, 6 and 5 meet the [positive Borda criterion](../../fairness/FORMAL.md). Number the goods 1 through 6 in one common ranking. Raise only B’s top value from 6 to 6+δ for δ > 0. Sincere play is unchanged. B gets goods 2 and 6 worth 5+1=6. A gets 1 and 5. After removing good 5 from A, B still values the remaining good at 6+δ. This violates EFX. There is no least positive real bonus. The smallest positive integer bonus is 1.

### 原来 24 个顺序的变化 / What happens to all 24 original orders?

仍只提高 B 的第一名，令 δ ≥ 0。下表限于原先合格的顺序，用 0 起算的 p、q 表示 B 的两次轮次。等于上限仍然合格。

Keep the bonus δ ≥ 0 on B’s first score alone. Restrict attention to the originally accepted orders. Write p and q for B’s zero-based turns. Equality with a finite limit is allowed.

| 条件 / Condition | 顺序数 / Orders | 仍合格的增幅 / Bonuses preserving EFX |
|---|---:|---|
| p = 0 | 8 | 全部 / All |
| p > 0, p + q = 6 | 8 | δ = 0 |
| p > 0, p + q = 5 | 6 | 0 ≤ δ ≤ 1 |
| p > 0, p + q = 4 | 2 | 0 ≤ δ ≤ 2 |

A、C 的估值和取物过程不变。若 B 先取，必拿到自己的第一名，任何对手删一件后只剩一件。否则 B 在两次取物时至少拿到 6−p 和 6−q 分，因为每次仅有轮次编号那么多件已被取走。对手留下的一件至多值 6+δ 分，故 δ ≤ 6−p−q 足够。若超过，共同排名下 B 恰得 12−p−q 分。让首位选手保留第一件，B 就会嫉妒。枚举前后两半的排列并按 F1 的条件筛选即得上表。

A’s and C’s valuations and all sincere choices stay fixed. If B picks first, B gets the top good and any other bundle retains only one good after deletion. Otherwise B’s two picks are worth at least 6−p and 6−q, since only p and q goods have gone at those turns. One retained good is worth at most 6+δ. Hence δ ≤ 6−p−q suffices. Beyond this bound identical rankings give B exactly 12−p−q. Let the first picker retain the first good and B envies them. Filtering pairs of permutations by F1 gives the counts above.

## 复查 · Check offline

在仓库根目录运行，使用 Python 3.10+ 标准库。Run from repository root with Python 3.10+ and the standard library.

```sh
python -B evidence/claims/check.py
```

脚本检查双语字段、编号、来源及本地路径，核对部分 Lean 声明名。它直接读取冻结表，复算 T1，检查 T3 的全部 4,096 种集合和 Q1 的 660 对补表。Q3 按轮次枚举，D1、D2 核算边际和端点金额，F3 枚举单个观察者的取物树并核对含 δ 的算式。脚本不核对所有文字、外部网页和证明。完整披露约束见 [verify.py](../../disclosure/verify.py)，形式化复核见 [VERIFY.md](../../VERIFY.md)。

The script checks bilingual fields, IDs, sources, local files and selected Lean declaration names. It recalculates T1 from the frozen extract, checks all 4,096 T3 subsets and the 660 Q1 pairs of completions, enumerates Q3 by rounds, checks D1/D2 margins and endpoint amounts, and checks F3 by observer play trees and coefficients of δ. It does not authenticate prose, external links or proofs. See [verify.py](../../disclosure/verify.py) for all reporting constraints and [VERIFY.md](../../VERIFY.md) for proof checks.

网页可按 `id` 取行，在 `zh` 和 `en` 间切换。`paths` 相对仓库根目录。`issue` 非空时指相关协作任务，可能是改变假设后的扩展。 / For display, select by `id` and switch between `zh` and `en`. Paths are repository-relative. A non-null `issue` links a related task, sometimes an extension with changed assumptions.
