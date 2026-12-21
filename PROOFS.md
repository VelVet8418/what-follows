# 证明接力 · Proof relay

[雪夜小旅店](https://velvet8418.github.io/what-follows/inn.html) · [Play in English](https://velvet8418.github.io/what-follows/inn.html?lang=en) · [认领与进度 / Claim a step](https://github.com/VelVet8418/what-follows/issues?q=is%3Aissue%20label%3Aproof-relay) · [分节地图 / Proof map](tourism/adaptivity/batches/higher/formal/community/README.md)

两张表各记三晚，重叠的夜晚只能填一个数。能不能让两张表都达到指定总数？用七个 Lean 模块就能开始做这道题。也欢迎只核对一个边界情形、指出纸面论证的缺口或带来更早出处。

In the two-batch problem, the provider answers a list of column queries before you choose the last list. The long-prefix case has a [written argument](tourism/adaptivity/batches/higher/LONG_PREFIX.md) and [internal AI-assisted checks](tourism/adaptivity/batches/higher_review/REVIEW.md). The [short-prefix theorem](tourism/adaptivity/batches/higher/formal/SHORT_FORMAL.md) has a Lean proof. The five targets below invite formal contributions. This page records the release snapshot. Check the linked tracker before starting.

## 五道题 · Five statements

| ID | Proposition | Required theorem name | First step |
|---|---|---|---|
| P01 | `CommonAllocation` | `common_allocation` | 两张表共用一行。Fill the intersection, then two disjoint remainders. Include empty and identical lists. |
| P02A | `ExactBudget` | `exact_budget` | 从前缀界推出最优深度。Apply the prefix bound to every competing depth. |
| P02B | `FromBoundary` | `from_boundary` | 先证条件推论。Assume OneOmission explicitly. Combine the boundary and short cases. |
| P02C | `OneOmission` | `one_omission` | 七节可分工。Choose one omitted column before seeing the replies. The follow-up may depend only on those replies. |
| P02D | `TwoBatchBound` | `two_batch_bound` | 合并一般上界。Combine B and C or give a direct proof for the stated domain. |

[P01 declaration and seven modules](tourism/adaptivity/batches/higher/formal/community/AllocationTarget.lean) · [P02A–D declarations, 116 modules together](tourism/adaptivity/batches/higher/formal/community/LongTargets.lean) · [Three-slip counterexample, formal criterion and prior work](tourism/adaptivity/batches/higher/inn/README.md)

**本版五题均有纸面依据，Lean 只检查了命题声明，尚待提交证明和独立人工复核。** P02B 的假设仍需 P02C。解决 P01 只完成第 5 节的一步。一般长前缀上界以及任意不等秩能否取到上界，请分别判断。

All five have written reasoning and type-checked statements. Their named proofs and independent human reviews are open here. A proof of the conditional P02B alone leaves its premise open. Sharpness at other ranks needs its own evidence.

## 四种记录 · Four separate records

| 标记 | What to link |
|---|---|
| 题目可检查 / Statement checked | A definition and `#check` output show that the proposition is well typed. |
| 纸面论证 / Written argument | Give the section, assumptions and any finite checks. Label internal AI readings. |
| Lean 已证明 / Lean proof | Give the theorem, exact commit, clean build, toolchain and axiom report. A named theorem must actually inhabit the target. |
| 独立人工复核 / Independent human check | A different person identifies what they checked, the version and method, AI assistance, outcome and remaining doubts. A human replay of one example covers that example only. |

These can coexist. An automated rerun supplies no independent human review. No status implies journal peer review, novelty, a causal effect or agreement with the interpretation of the data.

## 动手复验 · Local commands

Use Python 3.10+ and Lean 4.37.1 with the bundled libraries. Run from the repository root. Add `--lean PATH_TO_LEAN` to a build or check if Lean is outside PATH. The first two commands need only Python.

```sh
python -B tools/relay.py --list
python -B tools/relay.py P01 --init
python -B tools/relay.py P01
```

第二条只创建一次 `scratch/P01.lean`，已有草稿会原样保留。第三条只检查题目和依赖。打开草稿完成证明，再运行下面的命令。若要改做其他题，两处题号和文件名一起换。不要把含本机路径的完整日志、未完成草稿或编译缓存提交到仓库。

```sh
python -B tools/relay.py P01 --check scratch/P01.lean
python -B tools/relay.py P01 --check scratch/P01.lean --fresh
```

The draft intentionally starts with an unfinished proof. Keep the supplied import and namespace. A local draft can include helper lemmas. The checker accepts one trusted Lean file, builds the pinned dependencies, then imports the proposal into a second module that checks the required name against the original proposition and prints its axioms. The allowed set is `propext`, `Classical.choice` and `Quot.sound`. A dependency cache under `scratch/lean/` is keyed by the Lean version and module contents. Use `--fresh` for a clean handover. Lean source can execute code. Review files before running them. This script assumes trusted local inputs.

## 留言与交接 · Hand over one step

1. 先看带 [proof-relay 标签的任务](https://github.com/VelVet8418/what-follows/issues?q=is%3Aissue%20label%3Aproof-relay)。在已有任务下留言，写明题号、章节、要查的边界和交回什么。认领一小步即可，独立复核可以并行。维护者负责标签。请勿重复开同一题。
2. Attach a link to the exact commit or patch, a short account of assumptions, the clean command, result and axiom list. Explain AI use and unresolved dependencies. If a statement fails, include a counterexample or the earliest failed step. Request a separate review in the same thread.
3. If your result spans several files, list the imports in order and send a branch for integration. Include the finished sources under the [proof track](AGENTS.md), with an appropriate manifest, and run `python -B tools/check.py --track proofs --proofs-only`. Keep the target unchanged. Discuss a corrected proposition separately with the affected example. See [contribution and credit rules](CONTRIBUTING.md).

> P01 · I am checking the identical-list endpoint in Section 5. I will share the statement, version and a reproducible result here. / 我在核第 5 节两张表完全相同的端点，会在此贴出版本与复验结果。
