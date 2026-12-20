# Review of the rank-two exact-total bound

20 December 2026 · Internal AI review of an earlier manuscript and checker. The reviewer also edited the [current manuscript](EXACT_TOTAL.md) and [checker](check_exact.py). This is an informal mathematical assessment with finite tests. No external peer review or formal verification is claimed.

**Verdict.** I found the upper bound and the attaining family convincing for positive integer capacities, fixed integer row totals, and deterministic worst-case column queries when the rank-two test requires its full row total. Exchanging the two rows preserves the decision problem. The proof depends on the first row having at most two positive entries on success. It does not give the same upper bound for a lower rank-two threshold.

## Changes and points checked

* **Discrete slack.** The earlier wording left the type of the second threshold implicit. With a real threshold the alternatives $\sigma=0$ and $\sigma\ge1$ can miss a case. Rounding the threshold up first preserves all decisions. This convention is now explicit.
* **Lower bounds.** For a passing row with two positives, any hidden entry of value at least two can donate to a hidden zero. The second positive may be a unit. The three-hidden-column condition matters here. In (3), the adversary commits to a passing unit location before responding to the decisive question in $J\cup K$. This is compatible with all earlier zeros and still forces the last question in $G$. The lower bounds apply to the original tree. They need not describe a lower bound conditional on the first list.
* **Fixed lists.** To prove sufficiency it is enough to take final replies admitting success and prove that every completion succeeds. All other replies imply failure. This distinction matters for arbitrary failing rows with several small unobserved entries. Sections 3 and 5 now spell it out.
* **The last possible ordinary column in Section 6.2.** If $u>2$ then $c_p<R-2$. On a passing row with at least two at $p$, the unique other positive must carry at least $u$. When $|E|\le a$, it cannot be in $C$ because $E$ has already answered zero. This proves $u\le b$ without presuming that $E$ is nonempty. Next, a passing positive of size at least two in $X$ requires an ordinary partner of capacity at least $R-\sigma>c_p$. The two partner requirements may come from different rows. Their maximum is a valid lower bound on the largest ordinary capacity, as needed for $w\le\min(\sigma,c_p)$.
* **Attainment.** The support and second-row witness must be disjoint by the capacity of the largest $k+1$ columns. In the all-zero first reply the varying passing rows share one second list. Once $i$ and $O$ have been forced, at most $k-1$ further columns can be queried, leaving a hidden unit column. The move from it to a hidden column of $C\setminus\{i\}$ uses a pair of inputs with identical full transcripts. This verifies the claimed lower bound without assuming that either list is a prefix.

## Reproduction

Run both commands here with Python 3.10 or later and the standard library.

~~~sh
python -B check_exact.py
python -B review_exact.py
~~~

The first script tests 112 settings. It generates passing rows by support and tracks single-unit transfers that change the decision. For any fixed replies the feasible rows are connected by such unit moves if the label restriction is dropped. Move a unit from an excess to a deficit relative to the target row, decreasing the distance at each step. Thus both labels remain possible exactly when a decision-changing transfer is still hidden. This justifies the sequential recurrence and the test for a resolving list. All seven top-level plan cases occur. The last instance has sequential depth 5 and constructed cost 7.

The [second script](review_exact.py) imports the first to obtain the proposed lists and reported depth. It independently generates **all** feasible rows, evaluates the two peak tests directly, and computes both optima from their labels. For sequential cost it tests increasing depth budgets by splitting the feasible rows on every informative coordinate. For two batches it tries every first set within a proposed budget. For each reply admitting success, one common second set must distinguish every compatible passing row from all failing rows. A shorter list can be padded. Replies that admit only failure need no questions. Sequential cost is a lower bound because the two lists can be read in order. Finally, the script replays the proposed lists on both labels and checks every terminal transcript.

| Sample | Settings | Distinct decisions within fixed capacities and total | Row replays | Settings with $B_2>D$ | Plan above $B_2$ |
|---|---:|---:|---:|---:|---:|
| Grid | 35,852 | 3,356 | 1,140,934 | 0 | 1,636 |
| Attainment | 3 | 3 | 13,827 | 3 | 0 |
| Targeted | 3 | 3 | 10,694 | 0 | 1 |

The grid uses $3\le m\le7$, sorted capacities from 1 through 5 with sum at most 12, every interior integer total, $2\le k<m$, and $0\le V\le T_k(c)+1$. Counts of distinct decisions reuse identical label vectors only for fixed capacities and total. The gap is zero throughout this grid. The separate attainment tests use $q=k-\lceil k/2\rceil$ and $t=k$ for $k=2,3,4$. They give $(D,B_2)=(3,4),(4,5),(5,7)$ respectively. The three targeted settings exercise Section 4, the small-$Y$ branch of Section 5, and a positive of size at least two in $X$ in Section 6.2. In all samples the plan cost is at most $D+\lfloor k/2\rfloor$. An upper-bound plan may exceed the optimal two-batch cost.

## Version record

SHA-256 values use bytes with CRLF replaced by LF. The original inputs are identified here for provenance. Reproduction uses only the current scripts.

| File | SHA-256 |
|---|---|
| Original manuscript | `15960068100abc7b63aaf305d2647d64ea20e90a0f8eebff6bb55178e179babd` |
| Original checker | `63a7fb1335928604f28bf1402a41d847f8d478dabc3ce381e4169fb2382c72c7` |
| EXACT_TOTAL.md | `73c5d1f8a59b9440a00c1ca22f3226d67ac10c75ab92e9df519e6a522fa8ee16` |
| check_exact.py | `a62ccd04b6cc5a039d8cfa5e15bcf2f1ed5af4a72ef193fd8d074afb6fa66f82` |
| review_exact.py | `0614e213a065da3b7eb24f7886d07d7ef2bac55e91c2526da7e91d84a3af43fd` |
