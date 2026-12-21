# Bring one claim · 带来一句能检验的话

**哪一个数字会让你改变判断？** 欢迎带来一个反例、重复实验、原文定位或完整证明。可以只写中文或英文。没有代码也可以提交材料。请勿上传个人信息、私有账簿、未经授权的论文全文或非公开数据。

- [研究任务](https://github.com/VelVet8418/what-follows/issues) 用来记录可以独立验收的工作。在任务下说明你打算核哪一小步，查看已有回复，避免无意重复。两份独立复算很有价值，可以事先说明计划各自盲核。
- [讨论区](https://github.com/VelVet8418/what-follows/discussions) 欢迎尚未成型的问题。可以从“我手上只有这张表，它能不能说明……”开始。
- [提交更正](https://github.com/VelVet8418/what-follows/issues/new/choose) 请提供一个能定位的版本或来源，说明原结论在什么条件下需要修改。发现已有答案、零结果或复现失败都是有用的贡献。

## What belongs in a contribution

[证明接力 · Proof relay](PROOFS.md)　从 [雪夜小旅店](https://velvet8418.github.io/what-follows/inn.html) 或五道 Lean 题开始。在[已有接力任务](https://github.com/VelVet8418/what-follows/issues?q=is%3Aissue%20label%3Aproof-relay)下留言认领一步。Use `python -B tools/relay.py --list` for the task names. Distinguish a checked statement, a written argument, a Lean proof and an independent human review.

1. **A precise statement.** Name the decision, unit, population, period and observer. Mark synthetic values where they first appear. State exactly which observations are available.
2. **A reason to believe or reject it.** Give a small counterexample, a proof, or a reproducible comparison. For a counterexample show every promised constraint and the conclusion that fails. For empirical work distinguish calculation, association and any causal identification assumptions.
3. **A way to retrace it.** Link original material and a section, table, theorem or page. Record the date, version, licence, transformations and command. If only an abstract is accessible, say so. Link a lawful copy instead of attaching copyrighted full text.
4. **A limit.** Give one setting outside the claim or one assumption that carries it. A successful finite search does not certify all instances. A missing keyword does not establish novelty.

Describe material AI assistance, including what a person or program actually checked. Do not attribute an AI result to a human reviewer. Use the factual record when contributions overlap. A code contribution does not grant blanket paper authorship or transfer someone else's result to the project.

## Code and data

Use a branch for one question. Pick one of `tourism/`, `tourism/adaptivity/`, `fairness/`, `disclosure/` or `evidence/`. Use the `proofs` track for `tourism/adaptivity/` and the `tourism` track for the rest of that directory. Here is one example in a clone of your fork.

```sh
git switch -c tourism/check-one-region
python -B tools/check.py --track tourism
```

Use the matching track name. The standard checks run on Python 3.10+ without network access. For formal changes run `python -B tools/check.py --track tourism --proofs-only` or the corresponding track. Include the axiom report for a new headline theorem. Keep proof stubs, private working data and unpublished manuscripts out of the release tree. Use `scratch/` locally. A new dataset belongs in a new snapshot with its own provenance. Preserve the old version so earlier claims remain testable.

Contributors may send a patch against one track. The integration maintainer reconciles any changed conclusions, proofs, papers and web exports. The maintainer runs `python -B tools/export.py`, then the [verification steps](VERIFY.md). Never edit generated files under `docs/assets/*.js` directly.

## Review and corrections

The initial release is AI-assisted and open for independent review. A project maintainer reviews the evidence before merging public changes. We welcome checks from readers who did not write the original argument. Include the precise version checked and disclose relevant interests. Reproduction of numbers, inspection of a source and a formal proof should be reported separately. A working note remains a working note unless its publication status changes.

When a counterexample survives replay, keep the example as a regression test. Mark the superseded claim, narrow it or withdraw it in the same change, and link the correction to the version it affects. If a prior source subsumes a claim, credit the original author, date, result and remaining difference. Never erase the history of a substantive correction. Questions about attribution can be raised in a public issue using the evidence form. Please omit personal data.

Discuss the argument in good faith. No harassment, intimidation, exposure of private information, spam or discriminatory attacks. Maintainers can remove harmful content or limit participation to protect contributors. Research disagreements should be resolved with the underlying source, a checkable example or an explicit unresolved status.

By submitting work, confirm that you can share it under the [applicable terms](NOTICE.md). Third-party data and media must retain their permissions and credit. Identify a preferred credit name or public handle if desired.
