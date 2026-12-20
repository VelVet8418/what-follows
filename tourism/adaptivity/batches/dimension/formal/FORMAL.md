# Minimum dimension for the full fixed-list saving

[DimMain.lean](DimMain.lean) proves two statements in Lean 4.37.1. All column capacities are positive integers. The ranks satisfy $h,k\ge 2$. Let $F$ be the minimum length of a sufficient fixed list and $D$ the minimum worst-case depth of a deterministic decision tree.

| Theorem in `Transfers` | Conclusion |
|---|---|
| `dimension_gap` | If $m\le h+k$, then $F\le D+\max(h,k)-1$. |
| `full_saving_iff` | An instance with both row totals positive and $F-D=\max(h,k)$ exists exactly when $m\ge h+k+1$. |

The first theorem allows any natural first-row total $R$ and arbitrary integer caps. The decision [`voteN`](../../../general/Top.lean) uses strict comparisons, so inclusive thresholds $U,V$ in the [mathematical proof](../DIMENSION.md) correspond to caps $u=U-1$, $v=V-1$. The second theorem uses [`compact_matching`](../../compact/CompactMatch.lean) with $M=4$ for existence. These statements concern the unrestricted fixed-list optimum $F$. They impose no improved bound on the optimum prefix length in capacity order.

## Proof guide

The intermediate declarations are in `Transfers.Dimension`.

* [DimCore.lean](DimCore.lean) and [DimOrient.lean](DimOrient.lean) extract a changing transfer at the boundary under the putative equality $F=D+\max(h,k)$. Row reversal preserves both optima.
* [DimReply.lean](DimReply.lean) proves `obstruction`. A rule may use the preceding distinct questions. Opposite completions at every history of length at most $D$ rule out a solving tree of depth $D$. [DimSlots.lean](DimSlots.lean) and [DimTiming.lean](DimTiming.lean) implement ordered replies.
* [DimJoint.lean](DimJoint.lean) proves `simultaneous` when both rows fail on the same side. [DimHeavy.lean](DimHeavy.lean), [DimLow.lean](DimLow.lean) and [DimThin.lean](DimThin.lean) reduce one failed row to the overlap case.
* [DimSymmetry.lean](DimSymmetry.lean) proves `block_obstruction`. An independent change outside a symmetric group can force one question beyond those needed to distinguish an internal pair. [DimSingleton.lean](DimSingleton.lean) and [DimSupportBase.lean](DimSupportBase.lean) derive the support test.
* [DimSupportMove.lean](DimSupportMove.lean) through [DimSupportEnd.lean](DimSupportEnd.lean) prove `Support.impossible`, covering the [remaining support case](../SUPPORT_CASE.md) under the two assumed optima. In [DimMinimum.lean](DimMinimum.lean) the empty column $j$ joins $Y$ with one position removed, giving a target even if all the latter positions were asked. [DimNext.lean](DimNext.lean) uses two sets larger than the question budget to find a hidden pair directly.
* [DimMain.lean](DimMain.lean) combines these cases with [`rank_gap`](../../../general/RankBound.lean). The saving is already zero at depth at most one, because such a tree gives a fixed list.

## Rechecking

[MODULES.txt](MODULES.txt) lists 108 source files relative to the `adaptivity` directory in dependency order. The first 60 entries reproduce the compact construction's manifest. The last 48 are the files in this directory. Use Lean 4.37.1 with its bundled libraries, an initially empty output directory on `LEAN_PATH`, and a separate invocation for each source.

```text
lean -j1 -t0 -DwarningAsError=true -R <source-directory> -o <output-directory>/<stem>.olean <source-file>
```

The final three `#print axioms` reports list only `propext`, `Classical.choice` and `Quot.sound`. No finite enumeration is needed for these results.
