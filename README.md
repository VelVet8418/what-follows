# What Follows? · 推得出吗？

**How much evidence does a management decision need?** An open research project in tourism, fair division and financial reporting. We turn a sentence into a precise question, give two possible worlds that test it, and look for the smallest extra observation that settles it.

[登上夜车](https://velvet8418.github.io/what-follows/) · [English edition](https://velvet8418.github.io/what-follows/?lang=en) · [Research tasks](https://github.com/VelVet8418/what-follows/issues) · [Welcome · 社区第一帖](https://github.com/VelVet8418/what-follows/discussions/6) · [Discussions](https://github.com/VelVet8418/what-follows/discussions) · [Join in 中文 / EN](CONTRIBUTING.md)

[![A fictional night train above the river, an original illustration for What Follows](docs/assets/illustrations/share.jpg)](https://velvet8418.github.io/what-follows/)

## 一张表，两个夏天

德国萨尔州把一年里住宿夜数最多的两个月加起来，除以全年总数。2024 到 2025 年，这个比重从 22.894% 降到 22.850%。按常住地拆开看，境内、境外两组的比重却都升了。关键在于，每组最忙的月份可以不同。

现在把今年的明细盖住，保留去年全表、今年各月合计和各组全年合计。只问七月，就能证明至少一组上升。要点名两组都上升，最短证据是六、七、八月。若事先不知道答案，还要对每张符合合计的表都判准，最坏要问十一个月。

**一道可以不断扩展的研究题**　哪些判断仅凭汇总表就成立？若不够，事后最短证据有多短，事前保证正确又要问几次？把对象从客源换成目的地、产品和营业区域，哪些证明仍然适用？

[亲手藏起九个月](https://velvet8418.github.io/what-follows/windows.html)　每个点代表一种披露方式。在萨尔州的 4,096 种选法里，恰好 515 种能证明两组都升。换一个地区，换一段旺季，或者只在自己的浏览器里试一份匿名表。选得不够，程序就能给出相容的反例。

[下一站，蒂罗尔](https://velvet8418.github.io/what-follows/calendar.html)　从一月拨到七月。一年覆盖的月份变了，最旺两月住宿占比的变化从上升 0.5923 个百分点变成下降 1.3400 个百分点。共 891 组比较有完整三年记录。按起始年对齐，任取两月时，只有 153 组的总体和两个客源组方向在十二种起始月下始终不变。[口径与复算](tourism/calendar/)

[夜间邮局 · 六枚邮票够吗？](https://velvet8418.github.io/what-follows/six.html)　两组各取最旺三月。一本十列的虚构账，逐次问五次总能判准。分成两封信，六枚邮票却怎么也不够。选一封信，程序会给你两张回信一样、结论相反的账。试对换一夜，看看哪一个门槛变了。

[九列也能难住两封信](tourism/adaptivity/batches/triple/nine/)　换一本合成账，11,234 种填法里只有 17 种达标。逐次问五列总能判准，分两次写信至少要问七列。[Lean 已验证](tourism/adaptivity/batches/triple/nine/NineExact.lean)。能再少一列吗？

[第十枚邮票，省得下吗？](https://velvet8418.github.io/what-follows/six.html#thirteen)　三本合成账的总列数和达标门槛相同，每次只把一列的容量从 2 减到 1，第二组总数也随之减少。分两批问，三本都要十问。逐列追问，分别只要九问、八问、七问。试写第二封信，再看[四项最优成本的 Lean 证明](tourism/adaptivity/batches/gap/gates/)。

[雪夜小旅店](https://velvet8418.github.io/what-follows/inn.html)　雪地里只有一串脚印。柜台上两张报表，每张都记了三晚八间夜。点亮四晚的窗，两张表能不能共用一本账？再翻开第三张。旅店是原创插画，账本是合成例子。[接力证明 P01](PROOFS.md) · [三张表与 1977 年的布尔函数判据](tourism/adaptivity/batches/higher/inn/)

[八月，只有一个](https://velvet8418.github.io/what-follows/august.html)　比利时卢森堡省，只看真实的七月记录就能排除两组都升。单看每一组，它又都可能升。两边的需求加起来，八月还少 **236,051** 夜。换成任何账本都必须判断正确，问满十次还能有两张表只差一次对换，答案却相反。[核验这段推理](tourism/portfolio/ADAPTIVE.md)

[1,136 盏灯，1,136 次比较](https://velvet8418.github.io/what-follows/records.html)　1,004 个否定答案中，有 81 个必须合看两组才能给出最短证据。试试选择不同的月份，下载真实回答和相容的假想账本。[核对样本和年份](tourism/portfolio/review/REVIEW.md)

[芝加哥的清晨](https://velvet8418.github.io/what-follows/hotel.html)　窗户亮着，酒店就一定在营业吗？读过照片，再读希尔顿财报。每扇窗代表一种可能的费用对账方式。把附注放回去，540 扇窗只剩 27 扇。[原文位置、假设与检验](disclosure/hotel/)

[看原表与反例](https://velvet8418.github.io/what-follows/read.html) · [换九种指标](https://velvet8418.github.io/what-follows/atlas.html) · [四地 49 张实景](https://velvet8418.github.io/what-follows/#fieldshot) · [照片来源和许可](docs/photos/) · [检索文献](https://velvet8418.github.io/what-follows/library.html) · [逐条对照 12 个命题与原文](evidence/claims/)

[七月挑战](https://github.com/VelVet8418/what-follows/discussions/8)　把你选的月份连同链接发到讨论区。能不能用三句话，让一位只看到这些数字的读者信服？

欢迎拿一条更早的文献、一份不同的公开报表、一段独立程序或一个能推翻结论的例子来。提交不要求论文或学术身份。请注明来源、假设和复现步骤。

**第一份贡献可以从读 25 个题名开始。** [抽一叠题名卡](https://velvet8418.github.io/what-follows/review.html)。选一个方向，写下判断和理由，再与 AI 初判对照。可以随时保存进度。分歧请带上作品 ID，在 [L01](https://github.com/VelVet8418/what-follows/issues/5) 留下你愿意公开的部分。

## Experiments and a reading room

| Start here | What to try | Evidence and scope |
|---|---|---|
| [Guest-nights in Saarland](tourism/README.md) | Exchange the group labels of 12,000 pairs of nights. The published margins survive while both group trends reverse. | [Eurostat extract](tourism/eu27.csv), [nine measures](tourism/sensitivity/README.md), [Lean certificates](tourism/Saarland.lean) |
| [Only one August](https://velvet8418.github.io/what-follows/august.html?lang=en) | For the published Belgian table, July alone rules out two increases. Even ten adaptive questions can fail on other tables with the very same margins. | [Case proof](tourism/portfolio/FORMAL.md), [adversary](tourism/portfolio/ADAPTIVE.md), [1,136 comparisons](tourism/portfolio/README.md) |
| [Six tickets, three guests](fairness/README.md) | Change the rank scores. One turn per person in each round can become impossible even when six universal orders still exist. | [Lean criterion](fairness/FORMAL.md), [prior work](fairness/sources.md), [independent comparisons](fairness/checks/comparisons.txt) |
| [One line of Apple’s annual report](disclosure/README.md) | Temporarily hide a sentence. Reconcile the same reported totals with three directions of change, then restore the sentence. | [Bounds](disclosure/Disclosure.lean), [minimum extra disclosures](disclosure/MINIMAL.md), [cut argument](disclosure/CUTS.md) |
| [A morning in Chicago](https://velvet8418.github.io/what-follows/hotel.html?lang=en) | Apply two notes to a model reconciling segment and consolidated Hilton fees. Keep a stronger assumption separate. | [Reconciliation](disclosure/hotel/), [filing review](disclosure/hotel/review/REVIEW.md), [formal scope](disclosure/hotel/FORMAL.md) |
| [Can we find an earlier answer?](evidence/README.md) | Follow a passage back to its source or challenge a topic assignment. | [20 selected readings](evidence/reading.md), [2,676 indexed work IDs](evidence/summary.json), [100 sampled titles](evidence/audit/README.md) |

A small decision problem connects the experiments. [Seven months](https://velvet8418.github.io/what-follows/questions.html?lang=en) suffice to exhibit three different numbers. **Two** observations can certify each individual table, **three** suffice for an optimal adaptive plan, and **five** are necessary for a fixed plan. [The mathematical note](tourism/adaptivity/ADAPTIVITY.md) studies how far the gap can grow. The seven-month data are synthetic. For two groups and two peak months, the maximum saving is zero for three months, one for four and **two** at every size from five on. [Try the five-month case](https://velvet8418.github.io/what-follows/questions.html?ledger=compact&lang=en#batches) · [Small dimensions](tourism/adaptivity/batches/compact/small/FORMAL.md). [Lean theorem and proof map](tourism/adaptivity/SHARPNESS.md). The [Saarland worst case](tourism/WORST_CASE.md) uses a different instance.

**Different peak lengths.** Let the two rows take their largest $h$ and $k$ counts, each rank at least two, and put $p=\max(h,k)$. For positive column totals and full-column queries, even a prefix in decreasing order of the totals needs at most $D+p$ questions, where $D$ is the optimal deterministic worst case. A [compact family](tourism/adaptivity/batches/compact/FORMAL.md) attains the full fixed-list saving $p$ at every size $m\ge h+k+1$. Its worst table-specific certificate and both adaptive costs equal $\min(h,k)$. The [small-size argument](tourism/adaptivity/batches/dimension/DIMENSION.md) proves this threshold is necessary. [Lean proof](tourism/adaptivity/batches/dimension/formal/FORMAL.md). [Earlier paper](docs/assets/adaptive-questions.pdf) · [Prior work on slice juntas and uncertainty](evidence/queries/NEIGHBORS.md).

**What if the provider accepts just two requests?** Each request can ask about several months. Each month costs one unit. In the seven-month example two requests achieve the adaptive optimum. In [a smaller example](tourism/adaptivity/CHALLENGE.md) a third request can save a question. For two peak months in each row, the maximum penalty is zero up to four columns and **one at every larger size**. [Lean upper bound](tourism/adaptivity/batches/formal/FORMAL.md) · [Matching family](tourism/adaptivity/batches/formal/SHARP.md) · [Choose the lists](tourism/adaptivity/batches/BATCH_PLAN.md) · [Discuss the result](https://github.com/VelVet8418/what-follows/discussions/7) · [Solver](tourism/adaptivity/FRONTIER_METHODS.md).

**Three busiest months per row.** The upper bound becomes $B_2\le D+2$. A [nine-column synthetic ledger](tourism/adaptivity/batches/triple/nine/) needs five questions sequentially and seven in two batches. Just 17 of 11,234 rows pass. The earlier ten-column example has 24,452 feasible rows and 13 pass. [Lean upper bound](tourism/adaptivity/batches/triple/FORMAL.md) · [Lean proof for every size from nine on](tourism/adaptivity/batches/triple/nine/#lean-4371) · [Family from ten on](tourism/adaptivity/batches/triple/lower/FORMAL.md) · [Example and verification](tourism/adaptivity/batches/gap/GAP_TWO.md) · [What is known at other ranks](tourism/adaptivity/README.md).

**What changes when one small column disappears?** In this [synthetic family](tourism/adaptivity/batches/gap/TWO_GATES.md) with four peaks per row, one, two and three unit columns give two-batch costs of eight, nine and ten. Sequential cost stays at seven and fixed cost at ten. [Lean verifies the four optima](tourism/adaptivity/batches/gap/gates/) for every common rank $r\ge3$ in this family. A loss of $r-1$ occurs at every size from $4r-3$ on. In the [thirteen-column challenge](https://velvet8418.github.io/what-follows/six.html?lang=en#thirteen), each of three synthetic ledgers needs ten queries in two lists. Their sequential costs range from seven to nine. Choose a second list and compare two complete ledgers that match both replies.

## Check it yourself

[The snowbound inn](https://velvet8418.github.io/what-follows/inn.html?lang=en) leads to [five Lean proof tasks](PROOFS.md). Try the synthetic ledger first. The [allocation criterion](tourism/adaptivity/batches/higher/inn/) and the short-prefix theorem have Lean proofs. The general long-prefix bound has a written argument and internal AI checks. All five named targets are open for formal contributions here.

Use Python 3.10 or later. The default checks use only the standard library, the files in this checkout and no network access.

```sh
python -B tools/check.py
python -B tools/check.py --track tourism
python -B tools/check.py --track proofs
python -B tourism/adaptivity/frontier.py --input tourism/adaptivity/five.json --two-rounds --depth
python -B tourism/adaptivity/batches/all_prefix_plan.py --input tourism/adaptivity/five.json
python -B tools/check.py --full
python -B tools/check.py --proofs-only
```

The last command requires Lean 4.37.1 on the path. Alternatively pass `--lean PATH_TO_LEAN`. Use `python -B tools/check.py --full --lean` for the combined run. Proof compilations use a temporary directory. No mathlib download is required. See [verification and scope](VERIFY.md).

Open [docs/index.html](docs/index.html) locally after cloning. The interactive site reads versioned files directly. A browser can also serve the site with `python -m http.server 8000 --bind 127.0.0.1 --directory docs`. Both [Chinese](docs/read.html) and [English](docs/read-en.html) text editions work without JavaScript. Changes to data require regenerating the site snapshots with `python -B tools/export.py` in the integration checkout.

Try the [two-letter experiment](https://velvet8418.github.io/what-follows/questions.html?lang=en#batches), [twelve starting months](https://velvet8418.github.io/what-follows/calendar.html?lang=en) or a [blind review of 25 titles](https://velvet8418.github.io/what-follows/review.html?lang=en). The [short-prefix supplement](tourism/adaptivity/batches/ONE_REPLY.md) completes the construction for two peak months without computing optimal tree depth. Its algorithm and runtime are separate from the existence proof in Lean.

## Working notes for independent review

* [One August, two possible increases](docs/assets/seasonal-evidence.pdf) · [TeX and exhibit checks](notes/records/) · [Try July’s answer](https://velvet8418.github.io/what-follows/august.html?lang=en)
* [When two batches cost two extra queries](docs/assets/sharp-queries.pdf) · [TeX, decision trees and projection checks](notes/sharp/) · [Play the ten-column example](https://velvet8418.github.io/what-follows/six.html?lang=en)
* [How many questions can adaptivity save?](docs/assets/adaptive-questions.pdf) · [LaTeX, examples and independent checks](notes/queries/)
* [What do aggregate peaks force locally?](docs/assets/aggregate-peaks.pdf) · [LaTeX, examples and discrete checks](notes/peak/)
* [Universal EFX drafts with agent-specific rank scores](docs/assets/fair-drafts.pdf) · [LaTeX](notes/draft/drafts.tex) · [proof map](fairness/FORMAL.md)

This is an AI-assisted research release. The notes have not been peer reviewed. We make no claim of discovery priority. Aggregation effects have prior literature, and the positive-Borda classification has a [prior public proof](fairness/sources.md). Lean verifies specified implications under assumptions. It cannot verify a source's interpretation, establish a policy effect, or show that the research literature has no earlier answer. The data screen is exploratory. Apple explicitly states the direction in its FY2025 filing. None of these exercises is investment advice.

[How to contribute](CONTRIBUTING.md) · [Verification](VERIFY.md) · [Licence and attribution](NOTICE.md) · [Cite this release](CITATION.cff)
