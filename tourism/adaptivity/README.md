# How costly is waiting for a reply? · 回信能省多少次提问？

[Try six stamps](https://velvet8418.github.io/what-follows/six.html?lang=en) · [Research supplement](../../notes/sharp/) · [Try four ledgers](https://velvet8418.github.io/what-follows/questions.html?lang=en#batches) · [Real Belgian totals](../portfolio/ADAPTIVE.md) · [Research note v0.2](../../notes/queries/) · [Contribute](https://github.com/VelVet8418/what-follows/issues/2)

An input has two rows of nonnegative integer counts. Every column total and the first row's annual total are known, so the second annual total is known too. Every compatible table is possible. Ask for a column and get its exact split at unit cost. The question is whether both rows clear their own peak threshold. A peak of length $r$ is the sum of the largest $r$ entries in that row. They need not be consecutive.

The decision is Boolean. No rounding error, missing replies or distribution over hidden tables enters the question. Costs are deterministic and worst-case. The same model can be used for arbitrary integer thresholds, or for the least integer giving a strictly larger share than last year. Check the inequality convention in each file. A cap $u$ passed by a strict inequality corresponds to the weak threshold $U=u+1$.

## Rank-three results · 两组各取最旺三列

[Five round profiles](batches/extensions/ROUNDS.md) give minimum dimensions for depths 3 through 7. With two lists the sharp uniform excess is zero up to four columns, one at five and [six](batches/extensions/SIX.md), and two from [eight onward](batches/extensions/EIGHT.md). At seven a loss of two requires [positive capacities, both cutoffs below their totals and exactly four versus six questions](batches/extensions/SEVEN_PROGRESS.md). Existence remains open. See the [formal classification](batches/extensions/formal/ThreeBySize.lean), [4 → 5 → 4 family](batches/extensions/FOUR.md), [reply-class theorem](batches/extensions/BALANCE.md) and [synthetic benchmarks](batches/extensions/data/).

## Five different budgets

1. $C(x)$ is the minimum number of actual answers needed to certify this table's decision. Choose the supporting months with hindsight.
2. $C_{\max}$ is the largest such minimum among tables with these public totals.
3. $D$ is the minimum depth of a correct sequential decision tree.
4. $B_2$ is the minimum worst-case total length of a first list and a follow-up list. The second list may use the first reply. Both lists may be empty.
5. $F$ is the minimum length of a list chosen entirely in advance. For comparison, $P$ restricts that list to a prefix sorted by decreasing column capacity, with ties fixed in any order.

The budgets satisfy $C(x)\le C_{\max}\le D\le B_2\le F\le P$. A particular table can have a short explanation and an expensive worst-case strategy. With the Belgian totals one real answer suffices, yet ten adaptive questions can still fail. The difference $F-C(x)$ does not measure adaptive savings.

## Where to start

| Example | Peak lengths | $D$ | $B_2$ | $F$ | What to check |
|---|---|---:|---:|---:|---|
| [Seven columns](SEVEN.md) | 2, 2 | 3 | 3 | 5 | Every table has a two-answer certificate or better. |
| [Five columns](CHALLENGE.md) | 2, 2 | 3 | 4 | 4 | Two requests lose one question. |
| [Compact five](batches/compact/FORMAL.md) | 2, 2 | 2 | 2 | 4 | One initial answer tells us which column, if any, to ask next. |
| [Eight columns](batches/gap/TWO_GATES.md) | 3, 3 | 5 | 6 | 7 | Remove a unit column from the nine-column ledger. |
| [Nine columns](batches/triple/nine/) | 3, 3 | 5 | 7 | 7 | There are 11,234 inputs and 17 pass. |
| [Ten columns](batches/gap/GAP_TWO.md) | 3, 3 | 5 | 7 | 7 | There are 24,452 inputs and 13 pass. |
| [Saarland](../WORST_CASE.md) | 2, 2 | 11 | 11 | 11 | Three published answers establish two increases. |
| [Belgian Luxembourg](../portfolio/FORMAL.md) | 2, 2 | 11 | 11 | 11 | July establishes a negative answer without attributing it to a group. |

The first four examples are constructed. In the last two, observed totals define the feasible set. Most tables in that set are hypothetical.

## A map of the bounds

Let $m$ be the number of columns, each with positive capacity, and $2\le h,k<m$ the two peak lengths. Write $p=\max(h,k)$ and $a=\min(h,k)$.

| Question | Statement | Verification and limits |
|---|---|---|
| How many fixed questions? | A fixed list must meet each pair supporting a decision-changing unit transfer. One may hide a largest equivalence class. | [Lean and prior slice literature](TRANSFERS.md) · [Data audit](../portfolio/FIXED.md) |
| Can fixed questions cost much more? | $P\le D+p$. From $m=h+k+1$ on, a family attains $F=P=D+p$ with $C_{\max}=D=B_2=a$. | [General upper bound](general/) · [Compact Lean construction](batches/compact/FORMAL.md). This lowers the sufficient dimension in the v0.2 paper. |
| How small can the table be? | A [dimension argument](batches/dimension/DIMENSION.md) rules out $F-D=p$ at $m\le h+k$. The distinction between $P$ and $F$ matters here. | [Lean proof of necessity](batches/dimension/formal/FORMAL.md) · [prefix separation](batches/dimension/prefix/PREFIX.md) · [Lean guide for the small-rank cases](batches/compact/small/FORMAL.md). At $h=k=2$ the exact maximum is $\min(2,m-3)$. |
| How much does limiting a plan to two requests cost? | At $h=k=2$, the maximum $B_2-D$ is zero through four columns and one from five columns on. | [Upper bound](batches/formal/FORMAL.md) · [matching family](batches/formal/SHARP.md) · [constructive policy](batches/BATCH_PLAN.md) |
| What about three peaks? | $B_2\le D+2$ when $h=k=3$. The bound is attained for every $m\ge9$. [Lean proof from nine on](batches/triple/nine/). | [Lean upper bound](batches/triple/FORMAL.md) · [ten-column proof](batches/gap/GAP_TWO.md) · [Lean sharpness from ten on](batches/triple/lower/FORMAL.md) |
| And higher ranks? | A [construction checked in Lean](batches/gap/gates/) gives loss $r-1$ at equal lengths $r\ge3$ for all $m\ge4r-3$. An ordered tree gives other lower bounds at unequal ranks. | [Equal ranks](batches/gap/EQUAL_RANKS.md) · [formal lower bounds](batches/triple/lower/FORMAL.md) · [unequal ranks](batches/gap/UNEQUAL_RANKS.md) · [small checks](batches/gap/UNEQUAL_CHECKS.md). [Lean proof for ranks 3 and 4](batches/ordered/FORMAL.md) gives costs 6 and 9 on thirteen columns. |

### Developments after the supplement

The [general two-list proof](batches/higher/README.md) gives the upper bound $B_2\le D+p-1$. Combining this written upper bound with the [two-gate construction](batches/gap/TWO_GATES.md) gives worst-case loss $r-1$ for $h=k=r\ge3$ at every size from $4r-3$ on. [Lean checks the construction](batches/gap/gates/), including every positive loss $e\le r-1$ at each size $m\ge 3r-2+e$. Holding $q$ fixed and adding unit columns keeps $D$ and $F$ fixed. Holding $m$ fixed gives examples with the same two-list cost and different sequential costs. The [earlier formalized family](batches/triple/lower/FORMAL.md) starts at $4r-2$. The proof splits at $P=h+k$. The [short-prefix review](batches/short_review/REVIEW.md) and [long-prefix review](batches/higher_review/REVIEW.md) record which snapshots were checked by separate AI readers. A [different proof](batches/exact/EXACT_TOTAL.md) obtains $\lfloor k/2\rfloor$ for $h=2$ when the first threshold equals its full row total. This additional restriction matters. For $P<h+k$, the [Lean proof](batches/higher/formal/SHORT_FORMAL.md) now gives $F\le D+p-1$ and even $F=D$ when $P=D+p$. The general long-prefix argument and the exact-total upper bound currently rely on written proofs and finite checks. Consult the individual Lean guides for formal scope.

Eight columns suffice. Can seven attain the same loss? See [the search records](batches/extensions/data/) and [discussion](https://github.com/VelVet8418/what-follows/discussions/7).

The [rank-three proof draft](batches/extensions/RANK_THREE.md), its [review snapshot](batches/extensions/review/RANK_THREE.md) and the earlier working paper preserve the questions open at those revisions. Consult the map above for subsequent results. Finite enumeration, a written proof and a Lean proof are separate forms of evidence. The lean files check mathematical implications under their definitions. They do not establish novelty, data provenance or an effect of changing reporting procedures.

## Reproduce or challenge

Run the following from the repository root. The first two checks use Python 3.10+ with its standard library. The third requires Lean 4.37.1.

~~~sh
python -B tools/check.py --track proofs
python -B tools/check.py --track proofs --full
python -B tools/check.py --track proofs --proofs-only
~~~

Read the [solver guide](FRONTIER_METHODS.md) before attempting a large table. The small search routines can be exponential. A useful counterexample contains capacities, row total, peak lengths, threshold conventions, a strategy with replayable branches and a lower bound that rules out cheaper strategies. The [open three-row question](https://github.com/VelVet8418/what-follows/issues/2) changes the number of groups. It is different from changing the peak length in a two-row table.

These are AI-assisted project drafts open to external review. See [nearest prior work](../../evidence/queries/NEIGHBORS.md) for distinctions in query models and benchmarks.
