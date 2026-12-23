# When two or three columns remain unread · 最后两三列的直接核验

已用完提问预算，还剩两列或三列。哪些门槛下，同一份回复仍能对应一份达标的账和一份不达标的账？[加速公式](terminal.h)一次求出所有门槛的答案。[对照程序](terminal_test.c)逐个列出剩余分配，重新选择每行最大的三项。最大容量为 15 的核验覆盖 **12,677,898,240 个局部状态**，没有发现差异。

| Maximum | Two hidden | Three hidden | Allocations tested | Threshold pairs compared | Disagreements |
|---:|---:|---:|---:|---:|---:|
| 8 | 9,801,000 | 47,371,500 | 605,211,750 | 32,931,360,000 | 0 |
| 15 | 1,358,346,240 | 11,319,552,000 | 350,906,112,000 | 25,672,743,936,000 | 0 |

The smaller range is nested in the larger one. The two totals at the right measure different work. Each allocation contributes to a union and an intersection. The final comparison checks all pairs of cutoffs together using machine words. These are **local tests** of the zero-budget calculation. They do not count distinct ledgers, rerun entire search layers or certify the recursive search in Lean.

## Reproduce

Use Python 3.10+ on a 64-bit little-endian machine with a C11 compiler. Supply `--cc` if needed. No network, external packages or stored grid results are required. The last command is much longer than the others.

~~~sh
python -B check_terminal.py 15 --sample 1000000
python -B check_terminal.py 8 --jobs 3
python -B rank_grid.py 8 12 --terminal --compare --controls-only --jobs 2
python -B check_capacity.py --terminal --vector 15 15 15 13 8 8 8
python -B check_terminal.py 15 --jobs 4 --native
~~~

Use `--terminal` with [rank_grid.py](rank_grid.py) for a bounded-capacity search. Omitting it uses the original recurrence. [check_capacity.py](check_capacity.py) accepts the same option when recomputing one vector or a sample. The alternative is disabled for searches with different cutoff origins, including the total and leading-column searches. The comparison against the independent Python recurrence needs [search_two.py](search_two.py) and its local dependencies.

## Counting the local states

For bound $b$, a state specifies a sorted positive tuple of two or three capacities $c$, a residual first-row total $r$ between 0 and $\sum c_i$ inclusive, and two known top triples. Each known triple is sorted with entries from 0 through $b$, with repetition. Allow even pairs of triples that could never have arisen from a common prefix. For each $c$ there are

$$
\binom{b+3}{3}^{\!2}(1+\textstyle\sum c_i)
\quad\text{states and}\quad
\binom{b+3}{3}^{\!2}\prod_i(1+c_i)
\quad\text{allocations over all states.}
$$

The second count follows by giving each allocation its own residual total. [check_terminal.py](check_terminal.py) computes both expectations separately from the C loops. Each comparison includes all $(3b)^2$ positive cutoff pairs. The direct test selects three maxima from the old triple and the new entries. It forms the union and intersection of the accepted cutoff rectangles. Their difference gives the set of mixed labels. The released checker also tests each bit of the shared rectangle table against the two inequalities.

## Extrema for one row

Write $M_i$ for the sum of the $i$ largest known entries, using zeros when necessary. For two hidden capacities $u\ge v$, the final score is the maximum of

$$
M_3,\quad M_1+r,\quad M_2+\max(x_1,x_2).
$$

The smallest possible last maximum is $\max(\lceil r/2\rceil,r-v)$, and its largest is $\min(r,u)$. At the endpoint where as much first mass as possible goes into the smaller column, the second row simultaneously attains its largest peak. Exchange rows for the other endpoint. Beyond the two resulting rectangles, both rows must rely on the larger column. Their required contributions there must sum to at most $u$.

For three hidden capacities $u\ge v\ge w$, the score is the maximum of $M_3,r,M_2+\max_i x_i,M_1+r-\min_i x_i$. Put

$$
L=\max(\lceil r/3\rceil,\lceil(r-w)/2\rceil,r-v-w),\qquad
H=\min(w,\lfloor r/3\rfloor).
$$

The minimum is $\max(M_3,r,M_2+L,M_1+r-H)$. To see simultaneous attainment, bound every new entry below by $H$ and above by the smaller of its capacity and $L$. The lower bounds sum to at most $r$. The upper bounds sum to at least $r$ by the three inequalities defining $L$. Integer values in those intervals can realize every intermediate total. The maximum score is $\max(M_3,r,M_2+\min(r,u),M_1+\min(r,u+v))$.

The two individual minima determine the cutoff rectangle accepted by **every** allocation. They need not occur on the same allocation.

## Simultaneous acceptance for three hidden positions

A witnessing triple can use zero, one, two or three hidden entries. Using zero or three is independent of the split. For one or two in each row, let $f,g$ be the required amounts from their chosen hidden positions after counting the best known entries. Use zero if the requirement is already met. The separate bounds by row total and chosen capacity must hold. In addition the union of the two chosen sets must have capacity at least $f+g$. These conditions suffice. Fill exclusive positions first for each requirement, then the shared positions. Distribute the remaining units to meet the row totals.

* **One and one.** Use different columns if either demand is at most $v$. Otherwise the two demands must fit together on $u$.
* **One and two.** In this order the possibilities are $f\le w$, $g\le v+w$, both $f\le v$ and $g\le u+w$, or $f+g\le u+v$. The first three use disjoint sets. The last shares a position in the two largest columns. Exchange the roles for two and one.
* **Two and two.** Each demand is bounded by $u+v$, and their sum is at most $u+v+w$. At least one demand is at most $u+w$. Give that row positions of capacities $u,w$ and the other row positions of capacities $u,v$.

The implementation stores rectangles and masks for upper bounds on the sum of the two cutoffs. If both maximum scores are attainable together, the union is a single rectangle. A fixed list reads the selected columns before reaching this step, leaving the hidden capacities in decreasing order. The separate [per-vector checks](data/README.md) test the integration with the search.
