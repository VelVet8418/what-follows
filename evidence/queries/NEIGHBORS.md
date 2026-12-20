# Which parts of the peak-query problem have precedents?

Targeted reading checked 20 December 2026. [Replay the searches](queries.tsv).

**The fixed-list formula follows from known symmetry arguments on the Boolean slice.** Prior work also gives additive, rank-dependent guarantees for selecting an uncertain item in a bounded number of batches. The papers checked here did not establish the particular bounds $F-D\le\max(h,k)$ or $B_2-D\le1$ for $h=k=2$ under the assumptions below. This search leaves priority and the status of other rank pairs unsettled.

## What the comparison holds fixed

Every integer vector $0\le x_i\le c_i$ with $\sum_i x_i=R$ is possible, with $m$ positive integer capacities. The other row is $y=c-x$. One query gives the exact pair $(x_i,y_i)$ at unit cost. The decision is whether both $T_h(x)>u$ and $T_k(y)>v$, where $T_j$ sums the $j$ largest entries. The ranks may differ. The two sets of maximizing positions may also differ.

$F$, $B_2$ and $D$ minimize the worst-case total query count over deterministic fixed lists, at most two batches of arbitrary size, and fully adaptive trees, respectively. A certificate for a particular input is a set of answers forcing its decision. The shortest certificate may depend on the entire input, even its hidden entries.

## A direct consequence of work on the slice

Filmus and Ihringer, [*Boolean constant degree functions on the slice are juntas*](https://doi.org/10.1016/j.disc.2019.111614), [arXiv:1801.06338v2, §2, “The slice”](https://arxiv.org/html/1801.06338v2#S2), [§3.1, Lemma 3.2 and proof of Lemma 3.3](https://arxiv.org/html/1801.06338v2#S3.Thmtheorem2). **Passages checked.** A function depends only on a given set of bits exactly when permutations of the remaining bits preserve it. Zero pairwise influence means invariance under a swap. Lemma 3.2 proves transitivity. The proof of Lemma 3.3 uses a vertex cover of the graph of influential swaps to obtain a determining set. The low-degree hypothesis in that lemma controls the size of the cover. The following deduction uses only the symmetry facts.

Replace column $i$ by a block of $c_i$ bits on the Hamming slice of weight $R$ in $N=\sum_i c_i$ positions. Lift **any** Boolean decision on the rows to this slice by taking each block sum. Every feasible row has a lift. Declare two positions equivalent if their transposition preserves the lifted decision on the entire slice.

1. Within each block all positions are equivalent. Across blocks a swap of unequal bits moves one unit between columns. Every feasible unit transfer can be realized this way. Thus the equivalence classes are unions of whole blocks, and a pair of columns in different classes admits a decision-changing transfer.
2. If a list omits blocks from different classes, such a swap gives opposite decisions with identical observed counts. Conversely, align the bits inside each observed block of two lifts with the same answers. The unseen bits have the same total weight, so one permutation of the unseen positions aligns those too. If all unseen blocks lie in one class, all these permutations preserve the decision.
3. Write $L$ for a class viewed as a set of columns. The minimum list length is therefore $F=m-\max_L |L|$. This also works after fixing answers, using the residual slice and the restricted decision. When no columns remain the cost is zero.

This is a grouping argument. Charging one query per **bit** instead gives $N-\max_L\sum_{i\in L}c_i$. For capacities $(4,1,1,1)$, $R=1$ and decision $[x_1=1]$, a single count suffices, while a fixed list of bits needs three. The example illustrates the general fixed-list lemma. In the special case of all capacities one, both peak sums are constant, $\min(h,R)$ and $\min(k,m-R)$.

Filmus, [*Junta threshold for low degree Boolean functions on the slice*](https://doi.org/10.37236/11115), [arXiv:2203.04760v2, §2, Lemma 2.2](https://arxiv.org/html/2203.04760v2#S2.Thmtheorem2). **Passage checked.** If every cross-pair between disjoint sets admits a decision-changing swap, a determining set must contain one whole side. Selecting one bit per block gives the same obstruction for columns. This is a useful precedent for lower bounds based on transfer witnesses. It supplies no peak-specific construction.

## Rank and batch guarantees under interval uncertainty

Julie Meißner, [*Uncertainty exploration*](https://doi.org/10.14279/depositonce-7327), TU Berlin dissertation, 2018. **Original passages checked** in the [repository PDF](https://depositonce.tu-berlin.de/bitstreams/c1fbdd11-9502-4825-9788-6820dfd1088d/download). Page numbers below are printed pages.

- [§4.3.1, Theorem 4.6, p. 78](https://depositonce.tu-berlin.de/bitstreams/c1fbdd11-9502-4825-9788-6820dfd1088d/download#page=84) gives at most $\mathrm{OPT}+\max\{1,j-1\}$ queries for selecting the $j$-th smallest element, taking $j\le n/2$ by symmetry.
- [§4.5, p. 86](https://depositonce.tu-berlin.de/bitstreams/c1fbdd11-9502-4825-9788-6820dfd1088d/download#page=92) permits up to $r$ batches of arbitrary size. [§4.5.2, pp. 97–100](https://depositonce.tu-berlin.de/bitstreams/c1fbdd11-9502-4825-9788-6820dfd1088d/download#page=103) includes a prefix algorithm ordered by lower interval endpoint (Algorithm 4.10) and a bound of $\mathrm{OPT}+j-1+\max\{j,\lceil n/r\rceil\}$ (Theorem 4.32).

These are exact-value probes and the batching rule matches. The intervals have no prescribed joint sum. The output is an order statistic or selected element. The benchmark $\mathrm{OPT}$ is the minimum sufficient query set for the **realized** instance, analogous to a certificate. The peak problem compares two algorithms' worst-case budgets. An additive guarantee against certificates would imply a corresponding worst-case upper bound if the task and domain matched, since every correct path is a certificate.

Erlebach, Hoffmann and de Lima, [*Round-Competitive Algorithms for Uncertainty Problems with Parallel Queries*](https://doi.org/10.1007/s00453-022-01035-6), [arXiv:2101.05032v2, §§2, 5–6](https://arxiv.org/html/2101.05032v2#S6). **Passages checked.** Theorem 20 bounds the number of rounds for selection relative to an optimum with bounded queries per round. The factor two concerns a ratio of rounds. Section 6 explicitly distinguishes Meißner’s bounded number of batches and gives conversions in Theorems 22–23.

## Three nearby objectives

| Source and evidence | Overlap and limit |
|---|---|
| Megow and Schlöter, [*Set Selection under Explorable Stochastic Uncertainty via Covering Techniques*](https://doi.org/10.1007/978-3-031-32726-1_23), [arXiv:2211.01097v2, §1](https://arxiv.org/html/2211.01097v2#S1), passage checked | A query reveals one weight. Their MinSet finds a minimum-sum set and its value. On the project domain, $T_h(x)=R-\min_{\lvert S\rvert=m-h}\sum_{i\in S}x_i$, with a second identity for $y$. Thus two tests of minimum sums suffice. Their independent random weights, expected competitive ratio and optimization output differ from coupled rows, worst-case cost and a Boolean decision. |
| Braverman, Mao and Peres, [*Sorted Top-k in Rounds*](https://arxiv.org/html/1906.05208v1#S3.SS1), arXiv:1906.05208v1, §3.1 and Appendix A, Corollary 8 and Lemma 17, passages checked | Two rounds are studied explicitly. Queries compare pairs and the goal is the ordered list of top items. Relative order alone cannot determine a sum threshold even with a fixed total. |
| Nielsen, Rohwedder and Schewior, [*Non-Adaptive Evaluation of k-of-n Functions*](https://arxiv.org/html/2507.05877v2#Thmtheorem1), arXiv:2507.05877v2, §§1–1.1, Theorem 1, passage checked | A fixed testing order may stop once certified. The gap of two is a ratio of expected costs for a threshold on independent Boolean outcomes with testing costs. A threshold on their number of ones becomes constant on a single Hamming slice. |

## Scope and reproducibility

[The index](queries.tsv) records 13 arXiv API searches and 11 Crossref title searches, including the exact GET URLs, limits and selected identifiers. Open a row's URL to rerun it. Results can change. Counts describe the first page returned, with overlap. They do not measure the number of relevant papers. Crossref matches titles approximately. Only cited passages were checked at the indicated level. DOI matches are bibliographic. The theorem numbering refers to the linked versions.

A1 and C1 recovered Byramji and Gerbner et al. A2 produced a misleading title. In [Li, Wu and Yang, arXiv:2403.03530v3](https://arxiv.org/abs/2403.03530v3), **abstract checked**, fixed weight counts accepting inputs of a Boolean function. A3 returned no records for its particular conjunction of terms and category filters. A5 and C6 led to the slice arguments. A9 and C2 led to the parallel-query article, whose reference 27 led to Meißner’s thesis. Citation lookups for the two slice query papers were rate-limited, so this is a targeted search with incomplete forward citation coverage. Different terminology and unindexed work may lead to further precedents.
