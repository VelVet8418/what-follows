# 题名抽查 · Title audit

**准备独立复核？先到[题名卡](https://velvet8418.github.io/what-follows/review.html)抽一个方向，只读题名。** 下文会出现项目的初判。可以在浏览器里标注并保存进度。要用 Python 查看结果，保留进度文件并在项目根目录运行 `python -B evidence/audit/compare.py FILE.json`，把 FILE.json 换成实际文件名。未填完时只显示进度。

**[Review 25 titles before reading further](https://velvet8418.github.io/what-follows/review.html?lang=en).** Select one track. Enter a label and a short reason for each title. The page only loads the AI readings when you request the comparison or restore an already compared track. Those readings are public elsewhere. Please report any prior exposure. No account, automatic submission or transmission of your notes is involved. Protect your exported files as you would a personal notebook.

The progress export can be restored in the same edition of the site. Run `python -B evidence/audit/compare.py FILE.json` with a progress export for an offline check. A completed file yields the counts by label pair and the IDs with disagreements. A separate comparison report includes both sets of reasons and is for reading only. The edition identifier binds the sample, the initial labels and both languages of the initial reasons. The browser keeps a temporary copy in the tab when available. It cannot attest to independent review. [Translation file](notes.en.json) · [Format and offline comparison](compare.py).

**AI-assisted preliminary assessment · 仅核对题名与元数据。** 本次归类由 AI 初判，尚无人类独立复判。抽查关注检索规则把什么带入了索引。未据摘要或全文判定研究质量，也未验证原文中的结论。这里没有开展系统综述。

The fixed sample checks broad topic fit only. The labels are provisional AI judgments. Equal draws from unequal tracks cannot be pooled to measure index precision. The 20 selected readings form a separate collection.

## 抽到什么

[索引](../works.json)按 OpenAlex 作品 ID 去重。每个 ID 在本版只属一个方向。各方向分别对 UTF-8 字符串 `what-follows/title-audit/v1/` 加完整 ID 求 SHA-256，按摘要升序取前 25 条，同值按 ID 升序。抽样单位保留同题的不同 ID。这个方法固定了顺序，方便他人逐项核对。它没有按各组规模分配名额。

| 方向 | 索引 ID | 抽查 | 直接相关 | 不确定 | 疑似错配 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 旅游 | 1,003 | 25 | 20 | 5 | 0 |
| 公平分配 | 427 | 25 | 25 | 0 | 0 |
| 披露 | 468 | 25 | 20 | 1 | 4 |
| 方法 | 778 | 25 | 19 | 4 | 2 |

[逐条判读](decisions.csv)保留了题名、记录类型、正则首次匹配的文本、判断和理由。各组样本小，上表只描述这些题名。零次错配也不足以说明该组没有问题。

- **直接相关**（`direct`）指题名明确涉及旅游季节性或游客疏导、公平分配、财务分部或分拆披露，以及从汇总数据推断、辛普森悖论、部分识别、因果可迁移性等方法之一。以所属方向为准。书评和勘误也可以命中。直接相关并不意味着能回答某一具体问题。
- **不确定**（`unclear`）指题名有两种合理解释，或只提到相邻话题。例如研究旅游季节工的留任，可能并未讨论客流变化。
- **疑似错配**（`mismatch`）指题名有明确线索表明关键词指向另一种含义。生态学中的推断与从群体统计推到个体的生态推断可能重叠。相机陷阱和沉积物 DNA 两条按前者初判，仅凭题名无法排除共用方法。

### 可直接检查的例子

- 披露第 13 条 `W1975110985` 研究分节 RNA 噬菌体。`confirms` 内的 `firm` 和后面的 `segmented` 意外满足了企业分部规则。第 21 条 `W2164944647` 的 `segments in geographic information` 指地理信息系统的几何线段。
- 公平分配第 13、14 条 `W1999566761` 和 `W4251903447` 题名相同，类型分别为文章与勘误。全索引有 2,543 种规范题名，其中 90 组对应多个 ID。同题也可能来自不同作者，不能一概合并。
- [三条排除示例](exclusions.csv)是从原始页定向挑选的反例，另列于抽样表之外。德文分部报告题名和保加利亚文旅游季节性题名均被英文规则挡下。还有一条 303 字符的英文分部报告题名超过 300 字符上限。17 个查询本身使用英语，返回字段没有语言代码。无法从这些例子估计语言比例、漏检率或召回率。

## 哪些状态尚未核实

2,676 条中有 1,600 条标作 `article`，另有预印本、数据集和 4 条勘误等。648 条缺少 DOI，其余 2,028 个 DOI 忽略大小写后互异。快照中没有标为已撤稿的记录。本次没有在线逐个解析 DOI、检查链接失效、后续撤稿、合并或版本替换。缺少 DOI、存在勘误或带开放获取标记，均不足以判定链接或研究是否有效。

## 20 条定向核读与索引的关系

[定向核读](../reading.md)每方向 5 条，含统计说明、申报材料和数学论文等。[核读表](../review.json)自报 17 条核对了全文中的相应位置，3 条仅核对摘要。本次只复算元数据与题名交集，没有重读原文。这组材料适合展示具体问题和出处，不能用来衡量索引准确率、领域覆盖度或问题新颖性。

规范化使用 [scan.py](../scan.py) 的 NFKC、空白合并和大小写折叠。精确同题共 5 项。余下 15 项可能存在异题或其他版本，未做模糊匹配。

| 核读 ID | 同题 OpenAlex ID | 额外核对 |
| --- | --- | --- |
| T03、T04 | W4412570463、W4413420088 | 题名与 DOI 一致 |
| F01、F05 | W7241997532、W7214725846 | arXiv 基础编号与 DOI 后缀一致，未验证版本 |
| F04 | W7154838042 | 核读指向 arXiv v1，索引指向期刊 DOI，仅题名一致 |

## 离线复算

在仓库根目录运行，使用 Python 3.10+ 标准库。脚本不发起网络请求。

```sh
python evidence/audit/sample.py
python evidence/audit/sample.py --draw
```

第一条命令检查快照内部一致性，重抽样并逐行比对保存的样本和标签格式，输出计数与核读交集。程序无法验证判断本身。第二条命令输出留空判断栏的 CSV。独立复核时可先记录自己的判断和理由，再按 ID 比对分歧，优先复核不确定和疑似错配项。

原始页未随索引提供。[排除表](../excluded.json)只保留 ID、查询编号和原因。默认运行只能核对排除示例的 ID 和原因。如持有原始页，可在第一条命令后加 `--pages PATH` 比对 [清单](../queries.json) 中 47 页的 SHA-256，重放筛选并核对三条排除示例的原题名。
