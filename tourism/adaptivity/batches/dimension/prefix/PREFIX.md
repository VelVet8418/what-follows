# A full prefix saving at the sum of the ranks

Let $h,k\ge 2$, $a=\min(h,k)$, $p=\max(h,k)$ and $m=h+k$. The [fixed-list dimension theorem](../formal/FORMAL.md) gives $F-D\le p-1$ throughout this dimension. For every such pair of ranks, [AtSumMain.lean](AtSumMain.lean) gives a single instance satisfying

$$
D=F=a-1,\qquad P=m-1=D+p.
$$

Here $D$ is the optimal worst-case decision-tree depth, $F$ is the shortest sufficient fixed-list length, and $P$ is the shortest sufficient prefix length in a given nonincreasing capacity order. The same instance works for every ordering of ties. Both row totals are positive.

## Statements in Lean

| Theorem in `Transfers` | Result |
|---|---|
| `AtSum.ordered_measures` | Explicit columns, row total, strict caps and costs with the smaller rank first. |
| `prefix_at_sum` | Either rank order. The two-batch optimum and the maximum over inputs of the minimum certificate size also equal $a-1$. |
| `prefix_fixed_separation` | No positive-total instance at this dimension attains $F-D=p$. An instance with $D=F<a$ attains $P-D=p$ in every capacity order. |

The last theorem combines [`full_saving_iff`](../formal/DimMain.lean) with the example here. The construction here addresses $m=h+k$ only.

## Construction and proof

[AtSumBase.lean](AtSumBase.lean) partitions the columns into $p$ columns $Y$ of capacity five, $a-1$ columns $O$ of capacity two and a unit column $j$. With the smaller rank first, set $R=2(a-1)+1$. The inclusive thresholds in the [mathematical example](../DIMENSION.md#why-the-prefix-can-still-attain-the-full-gap) are $R$ and $5p-1$. Since [`voteN`](../../../general/Top.lean) uses strict comparisons, the Lean caps are $R-1$ and $5p-2$.

[AtSumDecision.lean](AtSumDecision.lean) proves that the second test is equivalent to $x(Y)\le 1$. A witness using any column outside $Y$ has capacity at most $5(p-1)+2$. With $O$ full, the residual unit gives a first-row witness together with $O$, and the second test passes. If $O$ is short and the second test passes, both $j$ and $Y$ must carry one unit, and the deficit on $O$ is exactly one. All of $O$ remains positive, giving at least $a+1$ positive entries. No first-row witness of length $a$ can collect the full total. Thus the table passes exactly when $O$ is full.

[AtSumCosts.lean](AtSumCosts.lean) uses two placements of the residual unit.

* Place it at $j$. Any certificate shorter than $a-1$ misses some full member of $O$ and some empty member of $Y$. Transferring a unit between them changes the decision while preserving the answers. Every solving tree path is a certificate. Asking all of $O$ gives the matching upper bound for trees, fixed lists and two batches.
* Place it in $Y$. Every sorted prefix shorter than $m-1$ misses $j$ and some member of $O$. Transferring a unit from that member to $j$ changes the decision. The [general prefix bound](../../../general/RankBound.lean) gives the matching upper bound $D+p$.

[AtSumMain.lean](AtSumMain.lean) exchanges the rows when $h>k$, replacing $R$ by the complementary row total, swapping the caps and preserving all five costs.

## Rechecking

[MODULES.txt](MODULES.txt) lists 112 source paths relative to the `adaptivity` directory. Its first 108 entries reproduce [the dimension manifest](../formal/MODULES.txt) in order. The final four are the files here. Use Lean 4.37.1 with the bundled libraries. Set `LEAN_PATH` to an initially empty output directory and run a separate invocation for each file in order.

```text
lean -j1 -t0 -DwarningAsError=true -R <source-directory> -o <output-directory>/<stem>.olean <source-file>
```

The five `#print axioms` commands in [AtSumMain.lean](AtSumMain.lean) check `AtSum.Family.second`, `AtSum.Family.classify` and the three statements in the table. Each reports only `propext`, `Classical.choice` and `Quot.sound`.
