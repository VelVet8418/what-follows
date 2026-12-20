# Exact fixed-list saving for two peaks at every dimension

In [CompactSmall.lean](CompactSmall.lean), `Transfers.best_two_peak_constant_all` gives the smallest nonnegative uniform bound on $F-D$ for two peaks in each row. The domain has positive integer column capacities, positive row totals and arbitrary integer caps.

| Number of columns | Smallest uniform bound |
|---|---:|
| $m\le 3$ | 0 |
| $m=4$ | 1 |
| $m\ge 5$ | 2 |

Equivalently, the bound is $\min(2,\max(0,m-3))$. In Lean the inner maximum is implicit in natural-number subtraction.

## Why the threshold is exact

For **every Boolean decision** on this fixed-total domain, `Transfers.dimension_gap` in [CompactFour.lean](CompactFour.lean) proves $F-D\le\max(0,m-3)$. If a decision tree uses at most one query, its root already supplies a fixed list of the same cost. Otherwise $D\ge 2$, and the public sum permits the last column of any order to be omitted. This argument also covers zero capacities and infeasible domains.

In particular, attaining $F-D=\max(h,k)$ for ranks at least two requires $m\ge\max(h,k)+3$. When $\min(h,k)=2$ this is exactly $m\ge h+k+1$. The [compact construction](../FORMAL.md) supplies the converse. `Transfers.compact_threshold` proves the equivalence for either rank order.

## Four-column witness

`Transfers.compact_four` uses capacities $(3,2,2,1)$, row totals $2,6$ and strict caps $(0,4)$, corresponding to weak thresholds $(1,5)$. With indices starting at zero, `Transfers.Compact.Four.classify` reduces the decision to

$$
x_0=0 \ \land\ (x_1=0\ \lor\ x_2=0).
$$

Ask column 1. On a reply of 0, accept exactly if column 0 is zero. On a reply of 1, accept exactly if column 3 is one. A reply of 2 forces acceptance. Thus two queries in two batches suffice. On the passing row $(0,0,1,1)$ the failing completions $(0,1,1,0)$ and $(1,0,0,1)$ differ from it on disjoint pairs, so one disclosure cannot certify it. Hence $C_{\max}=D=B_2=2$.

The unit-transfer graph has all six edges. Lean checks that its largest nonedge class has size one by kernel reduction on this finite instance, then applies the [fixed-list minimum theorem](../../../Transfers.lean). Thus $F=3$. By the known total, every permutation has sufficient prefix length three, so $P=3$ for every order.

## Rechecking

[MODULES.txt](MODULES.txt) appends these two modules to the 60 entries in the [compact build](../MODULES.txt). Run the same Lean 4.37.1 checks from the `adaptivity` directory. The public `#print axioms` reports contain only `propext`, `Classical.choice` and `Quot.sound`.
