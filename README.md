# What Follows? · 推得出吗？

**How much evidence does a management decision need?** An open research project in tourism, fair division and financial reporting. We turn a sentence into a precise question, give two possible worlds that test it, and look for the smallest extra observation that settles it.

[登上夜车](https://velvet8418.github.io/what-follows/) · [English edition](https://velvet8418.github.io/what-follows/?lang=en) · [Research tasks](https://github.com/VelVet8418/what-follows/issues) · [Welcome · 社区第一帖](https://github.com/VelVet8418/what-follows/discussions/6) · [Discussions](https://github.com/VelVet8418/what-follows/discussions) · [Join in 中文 / EN](CONTRIBUTING.md)

## 从数据开始 · Start with the data

给出各月合计和两组客人的全年总数，还要查几个月才能判断两组是否都达标？我们把这个问题做成了可逐条复算的合成基准。

* **一个已证的例子。** 八个月的账，最多只能分两批问时要查 **7** 个月。允许三批就只需查 **5** 个月。[看策略和 Lean 证明](tourism/adaptivity/batches/extensions/STRICT_EIGHT.md)
* **一个开放问题。** 十个月的账，能否恰好需要八问，而且每问都得等一次回复？最大容量不超过 9 的 **596,124,510** 组设置全部排除。[提交构造或复算结果](https://github.com/VelVet8418/what-follows/discussions/11)
* **一项模型实测。** 同一题换两套字母、各测两次。80 道题里，完整图有 **47** 道四次全对，剪枝排序图有 **62** 道。后者少用 **43.3%** 的 token。[看逐题结果和局限](tourism/adaptivity/batches/extensions/REPEAT.md)

**Try a result offline.** [Download the benchmark ZIP](https://github.com/VelVet8418/what-follows/releases/latest), unzip it and open its top folder. With Python 3.10 or later, the first command verifies the files. The second reconstructs the 38,452 feasible ledgers for the example above and checks the published tables.

~~~sh
python -B verify_files.py
python -B tourism/adaptivity/batches/extensions/strict_rows.py
~~~

[Checking a source checkout instead?](VERIFY.md) · [Find a dataset](tourism/adaptivity/batches/extensions/data/) · [Submit a replication](CONTRIBUTING.md)

| 你想验证什么？ · Question | 下载 · Data | 如何复算 · Method |
|---|---|---|
| 第三批能省几问？ · A third batch | [38,452 certificates](tourism/adaptivity/batches/extensions/data/strict-certificates.csv) · [57 unresolved replies](tourism/adaptivity/batches/extensions/data/strict-rounds.csv) · [147 passing transcripts](tourism/adaptivity/batches/extensions/data/strict-pass.csv) | [Strategy, proof and data](tourism/adaptivity/batches/extensions/STRICT_EIGHT.md) |
| 同样的提问预算能少等几轮？ · Rounds | [25 costs](docs/rounds.csv) · [993 grid cases](tourism/adaptivity/batches/extensions/data/round-witnesses.csv) · [75,757 vectors](tourism/adaptivity/batches/extensions/ROUND_GRIDS.md#recheck-one-vector) · [144 constructed](tourism/adaptivity/batches/extensions/data/round-ladder.csv) | [Search and replay](tourism/adaptivity/batches/extensions/ROUND_GRIDS.md) |
| 九列容量可以有多大？ · Unbounded family | [2,618 representatives](tourism/adaptivity/batches/extensions/data/ladder-classes.csv) · [Exact counts](tourism/adaptivity/batches/extensions/data/ladder-counts.csv) | [Reduction and solver](tourism/adaptivity/batches/extensions/LADDER.md) |
| 限制在两批会多问几次？ · Two batches | [99 witnesses](tourism/adaptivity/batches/extensions/data/two-extra.csv) · [230,622 vectors](tourism/adaptivity/batches/extensions/data/capacity/) · [Grid counts](tourism/adaptivity/batches/extensions/data/ranges.csv) | [How eight columns suffice](tourism/adaptivity/batches/extensions/EIGHT.md) · [Open case](tourism/adaptivity/batches/extensions/SEVEN_PROGRESS.md) |
| 哪一列最值得问？ · Next question | [3,695 states](tourism/adaptivity/batches/extensions/data/decisions.csv) · [72 new cases](tourism/adaptivity/batches/extensions/data/decision-holdout.csv) | [Exact solver](tourism/adaptivity/batches/extensions/decision_bank.py) |
| 给决策图有多大帮助？ · Model runs | [648 paired scores](tourism/adaptivity/batches/extensions/data/decision-scores.csv) · [288 graph scores](tourism/adaptivity/batches/extensions/data/graph-scores.csv) · [320 relabelled](tourism/adaptivity/batches/extensions/data/shift-scores.csv) · [320 repeats](tourism/adaptivity/batches/extensions/data/repeat-scores.csv) | [Protocol and scorer](tourism/adaptivity/batches/extensions/DECISIONS.md) |

[下载数据包 · Download the benchmark kit](https://github.com/VelVet8418/what-follows/releases/latest) · [Data dictionary](tourism/adaptivity/batches/extensions/data/) · [Run offline](VERIFY.md) · [Seven-column discussion](https://github.com/VelVet8418/what-follows/discussions/7) · [Ten-column challenge](https://github.com/VelVet8418/what-follows/discussions/11)

All six rows concern **synthetic** ledgers. Search ranges overlap. A negative search covers only its stated range. For work with published data, start with [tourism](tourism/README.md), [financial reporting](disclosure/) or the [reading room](evidence/).

## 多等一次回信，能少查两个月 · A third batch saves two questions

八个月的合计为 **12、9、9、7、4、2、2、1**。两组客人各住了 17 和 29 晚。第一组最忙的三个月加起来要有 16 晚，第二组要有 24 晚。查一个月就知道两组当月各住了几晚。每批要一次选好月份，收到回复后再选下一批。

| 最坏要查几个月？ · Worst-case cost | 一批 · 1 | 两批 · 2 | 三批及以上 · 3+ |
|---|---:|---:|---:|
| [Lean 验证的最优值](tourism/adaptivity/batches/extensions/formal/StrictEightRounds.lean) | 7 | 7 | **5** |

**先查第四个月。** 第一组在这个月住了 0 到 4 晚，就接着查第一和第五月。住了 5 到 7 晚，就查第二和第三月。最后只需再查两个月。[完整规则](tourism/adaptivity/batches/extensions/STRICT_EIGHT.md)只有两行。逐行检查 **38,452** 种分配，**305** 种达标。若已经看到完整账本，想让别人核实结论，最难的一本需要出示 **4** 个月的记录。

Both rows can have nights outside their three busiest months. Under this strict condition, a two-question penalty first becomes possible at **12** for the largest capacity and **9** for the second largest. This ledger attains both. The [lower bounds](tourism/adaptivity/batches/extensions/EIGHT_LIMITS.md) depend on finite searches. The [costs](tourism/adaptivity/batches/extensions/formal/StrictEight.lean), [strategy](tourism/adaptivity/batches/extensions/formal/StrictEightRounds.lean) and [certificate bound](tourism/adaptivity/batches/extensions/formal/StrictEightCert.lean) have Lean proofs.

### 只改两个月，第三批还能省两问吗？

固定两组总数 **19、33** 和门槛 **18、28**。从第三个月移一晚到第四个月，再移一晚。三批的最优成本从 **5** 升到 **6**，又回到 **5**。

| 八个月的合计 · Monthly totals | 达标 / 可行 · Pass / feasible | 一批 | 两批 | 三批 | 四批及以上 |
|---|---:|---:|---:|---:|---:|
| 14 11 **11 7** 4 2 2 1 | 305 / 55,012 | 7 | 7 | **5** | 5 |
| 14 11 **10 8** 4 2 2 1 | 279 / 56,767 | 7 | 7 | **6** | 5 |
| 14 11 **9 9** 4 2 2 1 | 241 / 57,352 | 7 | 6 | **5** | 5 |

[这三种结果各自延伸到容量没有上限的一族账本](tourism/adaptivity/batches/extensions/STRICT_FAMILY.md)。只看达标行，保留每列取值相等、相差一和触及上下界的关系，就能确定任意批数的最优成本。[这条通用定理](tourism/adaptivity/batches/extensions/formal/PositiveTable.lean)和[三族账本的证据成本](tourism/adaptivity/batches/extensions/formal/StrictFamilyCert.lean)已用 Lean 证明。程序检查 [825 条达标行公式](tourism/adaptivity/batches/extensions/data/strict-forms.csv)和 [13 个代表](tourism/adaptivity/batches/extensions/data/strict-classes.csv)，并逐行复算 [108 组参数](tourism/adaptivity/batches/extensions/data/strict-replays.csv)。按列置换去重后有 90 组设置，**11,597,400** 个“设置与分配”组合中 **23,526** 个达标。

## 少寄一封信，要多问几次？ · The cost of one fewer round

**九个月，七问，六封信。** 旅店公开每月总夜数和两组客人的全年总数。你要判断两组各自最忙的三个月能否同时达标。每查一个月算一问，一封信可以查多个月。下面这本合成账有 206,032 种分法。逐次七问总能答对，但把七问装进六封信就做不到。多准备一问，一封信也够。

[亲手选月份](https://velvet8418.github.io/what-follows/rounds.html) · [Play in English](https://velvet8418.github.io/what-follows/rounds.html?lang=en) · [看两张回信相同的账](https://velvet8418.github.io/what-follows/rounds.html?n=9&mail=ABCDEFG#play) · [Why seven rounds?](tourism/adaptivity/batches/extensions/ROUNDS.md)

**Forcing all $d$ rounds at optimal cost $d$ takes exactly $d+2$ columns at minimum, for $d=3,\ldots,7$.** In each synthetic problem below, the cheapest guaranteed decision takes $d$ questions. Achieving this cost requires all $d$ rounds. Within a round you have to choose the whole list before seeing any replies. The table reports worst-case optima, with passing counts obtained by enumeration.

| Months | Pass / feasible | Best first month(s) | One fewer round | All $d$ rounds |
|---:|---:|---|---:|---:|
| 5 | 26 / 48 | B, C | 4 | **3** |
| 6 | 25 / 382 | C, D | 5 | **4** |
| 7 | 202 / 3,845 | C, D | 6 | **5** |
| 8 | 450 / 54,260 | A, B, C | 7 | **6** |
| 9 | 862 / 206,032 | G | 8 | **7** |

[Proof and assumptions](tourism/adaptivity/batches/extensions/ROUNDS.md) · [Lean theorem](tourism/adaptivity/batches/extensions/formal/RoundSharp.lean) · [Independent search](tourism/adaptivity/batches/extensions/check_rounds.py) · [Check the browser certificates](tests/rounds.js)

**最大列容量要多大，才会每问都等一次回信？** 在上表后四行，完整有限搜索给出的最小值依次是 **5、6、6、8**。九列时，容量上限为 7 的 29,330,686 组设置中没有一组必须七问七轮。上限放到 8，出现了 4 组。再放到 9，累计 **[12 组](tourism/adaptivity/batches/extensions/ROUND_GRIDS.md) / 289,166,592 组**，其中 10 组只能先查第七列。十列时，检查了上限为 9 的全部 **596,124,510** 组设置，没有八问八轮的例子。如果这种账本存在，至少有一列的容量要达到 **10**。可以逐行查看[十列的 43,758 组容量](tourism/adaptivity/batches/extensions/data/round-10-9.csv)和[六至九列的 31,999 组容量](tourism/adaptivity/batches/extensions/data/round-vectors.csv)，包括零命中的记录。

**[993 synthetic settings](tourism/adaptivity/batches/extensions/data/round-witnesses.csv) need at least four rounds at optimal cost.** Direct replay across 41,073,100 setting–row pairs finds 850 requiring four rounds, 93 requiring five, 38 requiring six and 12 requiring seven. These are the distinct hits from [two overlapping searches](tourism/adaptivity/batches/extensions/data/round-grids.csv). The [methods and code](tourism/adaptivity/batches/extensions/ROUND_GRIDS.md) distinguish the search for all cases through capacity 6 from the wider search restricted to $A=D=m-2$, where $A$ is the fewest rounds needed at cost $D$.

**把一列的容量放大到一百万，七问还需要七轮吗？** [这组九列构造](tourism/adaptivity/batches/extensions/LADDER.md)对任意整数 $b\ge8$ 成立。例如容量为 $(b,b,b-1,b-2,b-3,b-3,4,3,2)$，第一行总数为 $2b-1$，两行门槛分别为 $2b-2$ 和 $3b-3$。即使 $b=1{,}000{,}000$，想只问七次就必须先查第七列，最坏情况下每次都要等到回信才能继续。只给六轮就要问八次。

[Lean 验证的区间归约](tourism/adaptivity/batches/extensions/formal/LadderLimit.lean)把无界参数缩到 **2,618 个代表**。游戏与区间的对应依赖书面推导。程序复算全部代表，2,587 个只能先问第七列，31 个也可先问第八列。按容斥公式精确计数，**11,999,719,469,435** 个“设置与分配”组合中有 **276,266,711** 个达标。另用逐行枚举复查了其中 [144 组](tourism/adaptivity/batches/extensions/data/round-ladder.csv)，结果完全一致。代表与上面的 993 组有 12 组重合，合计 **3,599 组不同设置**。

### 两批提问的极限 · How much can two batches cost?

每封信的查账清单要一次写完。第二封可以根据第一封的全部回信再写。若逐次提问的最坏成本为 $D$，两封信的最坏成本为 $B_2$，限制为两封信最多多问几次？

| 列数 · Columns | 最大差距 · Worst $B_2-D$ | 证据 · Evidence |
|---|---:|---|
| 1–4 | 0 | [Dimension theorem](tourism/adaptivity/batches/extensions/formal/ThreeBySize.lean) |
| 5–6 | 1 | [六列上界与取等例子](tourism/adaptivity/batches/extensions/SIX.md) |
| 7 | **1 or 2 · 开放** | [Only $(D,B_2)=(4,6)$ can give 2](tourism/adaptivity/batches/extensions/SEVEN_PROGRESS.md) |
| 8+ | 2 | [八列实例与一般证明](tourism/adaptivity/batches/extensions/EIGHT.md) |

**八列最大容量放宽到 12。** [75,582 组容量](tourism/adaptivity/batches/extensions/data/capacity/)对应 **1,746,823,644** 组参数，共 21 组必须多问两次。仅最大容量恰为 12 的一层就有 [12 组命中](tourism/adaptivity/batches/extensions/EIGHT_LIMITS.md#the-layer-at-twelve)，其中一组两行都留有余量。

**八列时，同一本账同时达到三个最小值。** 两批比逐次多问两次，最大列至少要有 **9**，第二大列至少要有 **7**，较小的行总数至少要有 **13**。取容量 $(9,7,7,6,3,2,2,1)$，两行总数为 13、24，门槛为 13、19，逐次要问 5 次，两批要问 7 次。这个例子已用 [Lean 证明](tourism/adaptivity/batches/extensions/formal/EightExact.lean)。三个下界依赖[完整有限搜索](tourism/adaptivity/batches/extensions/EIGHT_LIMITS.md)，其中较小行总数不超过 12 的 **9,713,119,710** 组标准化参数都没有出现两问差距。

**Can we describe every example with second capacity at most 8?** Up to swapping the rows and permuting the columns, the [84 leader records](tourism/adaptivity/batches/extensions/EIGHT_LIMITS.md#classification-when-the-second-capacity-is-at-most-eight) give six isolated examples and one unbounded family. In each example one row total equals its cutoff and the other exceeds its cutoff by five. The classification depends on the search. The [family costs](tourism/adaptivity/batches/extensions/FOUR.md) have a separate Lean proof.

**七列只剩一种成本组合。** [Lean 证明](tourism/adaptivity/batches/extensions/formal/SevenGeneral.lean)允许任意列序和非负整数容量。如果七列真要多问两次，每列容量都必须为正，两行门槛都必须严格低于各自总数。逐次恰需四问，两批恰需六问。

**七列反例还需要多大的余量？** 假设最小两列的容量是 3 和 5。把两行总数各自减去达标门槛，两个差额相加，至少要有 **9** 才可能出现两问差距。一般地，最小两列为 $q,p$ 时，合计余量必须 **至少为 $p+q+1$**。这个必要条件来自[数学推导和 38 个检查程序](tourism/adaptivity/batches/extensions/seven/)，对其余五列没有容量上限。[等号情形的最后一步](tourism/adaptivity/batches/extensions/seven/SHORT_ONE.md)尚待独立审阅。这条余量界没有 Lean 证书。

**Finite search.** At seven columns we tested all **116,280** sorted positive capacity vectors with maximum at most **15**. Of **4,247,825,076** raw parameter settings, 10,427,645 survived the initial filters and **0** required two extra queries. The [new layer at 15](tourism/adaptivity/batches/extensions/data/capacity/c7-15.csv) adds 38,760 vectors. A separate [row-total search](tourism/adaptivity/batches/extensions/data/) through **15** found **0** in **16,644,684,884** settings. These scans overlap. The unrestricted seven-column question remains open.

**可以只复核一组容量。** 在[逐容量数据](tourism/adaptivity/batches/extensions/data/capacity/)中，七列 $(15,15,15,13,8,8,8)$ 有 420 组参数进入终检。264 组只要固定清单就能把额外成本控制在一问以内，另 156 组要看完第一批回答再选第二批。下载仓库后，用 C11 编译器运行 `python -B tourism/adaptivity/batches/extensions/check_capacity.py --vector 15 15 15 13 8 8 8` 即可重算这一行。[最后两三列的加速公式](tourism/adaptivity/batches/extensions/TERMINAL.md)另有穷举对照，容量上限 15 时共查 **12,677,898,240** 个局部状态，零差异。这个计数只衡量公式核验规模。

* **Eight columns suffice for a loss of two.** An [eight-column ledger](tourism/adaptivity/batches/extensions/EIGHT.md) takes five questions sequentially and seven in two batches. Across [99 distinct parameter settings](tourism/adaptivity/batches/extensions/data/) direct replay gives 78 cases with costs $(4,6)$ and 21 with $(5,7)$. The replay covers 1,460,651 setting–row pairs, of which 4,336 pass. Of the 99 settings, 98 have a worst-case minimum certificate of three columns and [one needs four](tourism/adaptivity/batches/extensions/STRICT_EIGHT.md). The [three search grids](tourism/adaptivity/batches/extensions/data/ranges.csv) overlap. Their counts must be read separately.
* **A larger column need not make questioning harder.** In an [unbounded family](tourism/adaptivity/batches/extensions/FOUR.md) increasing one capacity and one cutoff together gives sequential costs **4 → 5 → 4**, with two-batch cost fixed at 6. [A separate theorem](tourism/adaptivity/batches/extensions/BALANCE.md) shows when the most balanced questions fail to decide the predicate.

### 下一问选哪列？ · Can a model pick the next question?

在 [3,695 个合成决策状态](tourism/adaptivity/batches/extensions/data/decisions.csv)中，选最大容量列有 2,747 次最优。改为尽量缩小仍有两种答案的最大分组，命中 3,337 次。两种办法都只预测下一列。

**还要报对最坏剩余问数时，预计算的决策图能帮多少忙？** 我们固定题目和输出上限，让智谱服务在三种输入下作答。表中每格先列两项都对的题数，再列因长度上限而截断的次数。第二轮的 72 种图互不相同，也都没在第一轮出现过。

| 合成题组 · Jointly correct / cases · length stops | 原题 · Bare | 一步计数 · Counts | 决策图 · Graph |
|---|---:|---:|---:|
| 首轮 · Initial | 95/144 · 33 | 98/144 · 24 | 141/144 · 1 |
| 新题 · Held out | 13/72 · 55 | 13/72 · 57 | **69/72 · 1** |

The service returned `glm-5.3-flash`. On the 56 held-out cases requiring at least three more questions, joint scores were **1, 1 and 53**. Graph construction does the enumeration in advance. Of the 56 gains over bare input on the whole panel, 54 came on cases without a valid bare answer. These are workflow results on selected synthetic tasks.

[Methods and limitations](tourism/adaptivity/batches/extensions/DECISIONS.md) · [Per-item scores](tourism/adaptivity/batches/extensions/data/decision-scores.csv) · [72 separate test cases](tourism/adaptivity/batches/extensions/data/decision-holdout.csv) · [Offline verifier](tourism/adaptivity/batches/extensions/check_decisions.py)

**72 道新题的决策图可以缩小多少？** 如果某个内部选项只会给对手更多选择，就可以删去它。合并相同节点后，内部节点从 **1,958** 降到 **1,092**，内部选项从 **5,431** 降到 **2,411**。每道题的每一个首问成本都经[逐项复算](tourism/adaptivity/batches/extensions/decision_graphs.py)保持不变。

**图变小后，模型答得更准吗？** 在[另做的 288 次测试](tourism/adaptivity/batches/extensions/data/graph-scores.csv)里，完整乱序图与剪枝排序图的严格得分分别为 **69/72、65/72**。后者总用量从 312,565 降至 224,687 token，少了 **28.1%**。若允许唯一的 JSON 答案前后带说明，两者都是 69/72。[用自己的结果参测](tourism/adaptivity/batches/extensions/DECISIONS.md#score-your-own-run)。

**只换字母，还能两次都答对吗？** 在[另选的 80 道深层决策题](tourism/adaptivity/batches/extensions/SHIFT.md)上，每道题用两套字母，选项位置固定。只有两次都报对最优首问和最坏成本才算通过。完整乱序图通过 **60/80**，剪枝排序图通过 **68/80**。后一种表示多答对 18 道、少答对 10 道，配对检验 $p=0.185$，尚不足以断言准确率稳定提高。两次作答合计，压缩图在 78 道题上更省，总用量从 **1,141,686** 降到 **636,273** token，少了 **44.3%**。

**原样重测一次，结果稳吗？** 我们先[公开重测规则](https://github.com/VelVet8418/what-follows/blob/710bbe4c8aac4456213531e41297caaac0cd5f14/tourism/adaptivity/batches/extensions/REPEAT.md)，再把相同的 320 个输入各问一遍。按两套字母、两次测试都正确计分。

| [80 道题，两次测试](tourism/adaptivity/batches/extensions/REPEAT.md) | 四次全对 · All four | 深度 5 · Depth five | 截断 · Length stops | 总 token |
|---|---:|---:|---:|---:|
| 完整乱序图 · Full | 47/80 | 2/15 | 9/320 | 2,268,088 |
| 剪枝排序图 · Compact | **62/80** | 11/15 | 1/320 | **1,285,245** |

其中 26 题只有剪枝排序图四次全对，11 题只有完整乱序图四次全对。按题比较，配对检验 $p=0.020$。部分题目来自同一本账，事后把相同容量的题合为 33 组再比较，得到 $p=0.091$。准确率差距对分组方式敏感。用量的方向很一致，**80 题逐题合计都更省，总计少 982,843 token（43.3%）**。这里的用量不含预计算决策图的成本。全部实验共公开 **1,576 条评分**，多种条件复用了相同题目。

**怎样区分剪枝和排序的作用？** [新题与评分方案](tourism/adaptivity/batches/extensions/FACTOR.md)先于模型调用公开。每组容量只选一道题，深度 4 和 5 各 64 道，四种表示各用两套字母，共 1,024 个输入。这里用选项数减二就能猜中深度，难点在于选对唯一的最优首问。[下载 128 道题和每列精确成本](tourism/adaptivity/batches/extensions/data/decision-factor.csv)。

### Reproduce or challenge a result

Run from the repository root with Python 3.10+ and Node.js. These checks use only synthetic data and standard libraries.

~~~sh
node tests/rounds.js
python -B tourism/adaptivity/batches/extensions/check_rounds.py --full
python -B tourism/adaptivity/batches/extensions/check_release.py --full
python -B tourism/adaptivity/batches/extensions/check_decisions.py --full
python -B tourism/adaptivity/batches/extensions/check_round_data.py --extreme --jobs 2
python -B tourism/adaptivity/batches/extensions/check_graph_scores.py
python -B tourism/adaptivity/batches/extensions/check_shift_scores.py
python -B tourism/adaptivity/batches/extensions/check_repeat.py
python -B tourism/adaptivity/batches/extensions/ladder_intervals.py --full
python -B tourism/adaptivity/batches/extensions/ladder_counts.py
~~~

The first command checks **264,567** rows, **5,616** adversary nodes and **46,984** possible batches. The second independently solves all five instances. The third recomputes all 99 two-batch hits. The fourth rebuilds the next-question census and checks the score calculations. The fifth verifies coverage and replays all 61 cases with $A=D=m-2$. The next three check 288 graph scores and both runs of 320 presentations with relabelled options. The final two recompute the game and the exact counts for 2,618 representatives of an unbounded family. See [VERIFY.md](VERIFY.md) for Lean and the longer checks. AI assisted this work. The formal statements, finite runs and real-world interpretations have different scopes. Independent human review is open.

**可接手的两道题**　[七列能否让两批多问两次？](https://github.com/VelVet8418/what-follows/discussions/7#discussioncomment-20659062) [十列能否让八问必须分八轮？](https://github.com/VelVet8418/what-follows/discussions/11)在[社区讨论区](https://github.com/VelVet8418/what-follows/discussions)留下合成例子、复算记录、早期文献或反例即可。A useful first contribution is a single reproducible case. Please include column totals, row totals, cutoffs and the check you ran.

[![A fictional night train above the river, an original illustration for What Follows](docs/assets/illustrations/share.jpg)](https://velvet8418.github.io/what-follows/)

## 一张表，两个夏天

德国萨尔州把一年里住宿夜数最多的两个月加起来，除以全年总数。2024 到 2025 年，这个比重从 22.894% 降到 22.850%。按常住地拆开看，境内、境外两组的比重却都升了。关键在于，每组最忙的月份可以不同。

现在把今年的明细盖住，保留去年全表、今年各月合计和各组全年合计。只问七月，就能证明至少一组上升。要点名两组都上升，最短证据是六、七、八月。若事先不知道答案，还要对每张符合合计的表都判准，最坏要问十一个月。

**一道可以不断扩展的研究题**　哪些判断仅凭汇总表就成立？若不够，事后最短证据有多短，事前保证正确又要问几次？把对象从客源换成目的地、产品和营业区域，哪些证明仍然适用？

[亲手藏起九个月](https://velvet8418.github.io/what-follows/windows.html)　每个点代表一种披露方式。在萨尔州的 4,096 种选法里，恰好 515 种能证明两组都升。换一个地区，换一段旺季，或者只在自己的浏览器里试一份匿名表。选得不够，程序就能给出相容的反例。

[下一站，蒂罗尔](https://velvet8418.github.io/what-follows/calendar.html)　从一月拨到七月。一年覆盖的月份变了，最旺两月住宿占比的变化从上升 0.5923 个百分点变成下降 1.3400 个百分点。共 891 组比较有完整三年记录。按起始年对齐，任取两月时，只有 153 组的总体和两个客源组方向在十二种起始月下始终不变。[口径与复算](tourism/calendar/)

[夜间邮局 · 六枚邮票够吗？](https://velvet8418.github.io/what-follows/six.html)　两组各取最旺三月。一本十列的虚构账，逐次问五次总能判准。分成两封信，六枚邮票却怎么也不够。选一封信，程序会给你两张回信一样、结论相反的账。试对换一夜，看看哪一个门槛变了。

[九列也能难住两封信](tourism/adaptivity/batches/triple/nine/)　换一本合成账，11,234 种填法里只有 17 种达标。逐次问五列总能判准，分两次写信至少要问七列。[Lean 已验证](tourism/adaptivity/batches/triple/nine/NineExact.lean)。[八列也够](tourism/adaptivity/batches/extensions/EIGHT.md)。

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
