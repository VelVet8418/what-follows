# Seven rounds for arbitrarily large ledgers · 九列七问七轮的无界构造

把最大列容量调到一百万，仍有一本账必须分七轮才能用七问解决。先查哪一列也由题目决定。下面的构造对任意整数 $b\ge8$ 成立。用到的工具是区间推导、一个 Lean 归约定理和 2,618 组有限计算。原先逐行复算的 144 组保留作交叉检查。

[Representatives](data/ladder-classes.csv) · [Counts](data/ladder-counts.csv) · [Game solver](ladder_intervals.py) · [Lean reduction](formal/LadderLimit.lean) · [Direct replay on 144 settings](check_ladder.py)

## Result

Take any integer $b\ge8$. Use nine positive capacities in order A through I, with inclusive second-row cutoff $V=3b-3$.

$$
c=(b,b,b-1,b-2,b-3,b-3,j,3+s,2+s).
$$

Let $U=2b-2+s$ and $R=U+L$. The first row is any integer allocation $0\le x\le c$ of total $R$. The second row is $c-x$. A pass requires the three largest entries of each row to sum to at least that row's cutoff. A query reveals a full column. A batch is chosen before seeing any of its answers.

| $s$ | $j$ | $L$ | Optimal first columns |
|---:|---|---|---|
| 0 | 3 | 3 | G or H |
| 0 | $4\le j\le b-4$ | 1, 2 or 3 | G only |
| 1 | $5\le j\le b-4$ | 1 | G only |

**Every setting in the table has sequential optimum seven and requires seven batches at that cost.** With one to six batches the optimum is eight. Reading any eight columns always determines the last. The first-column statement refers to strategies achieving the seven-query budget.

For example set $b=1{,}000{,}000$, $j=4$, $s=0$, $L=1$. The first total is 1,999,999 and the cutoffs are 1,999,998 and 2,999,997. Exactly **14,999,898,000,686** first rows pass. G is the only optimal first question. The two commands below reproduce the game calculation and the counts independently of the CSV files. Their arguments are $b,j,c_H,L$.

~~~sh
python -B ladder_intervals.py --case 1000000 4 3 1
python -B ladder_counts.py --case 1000000 4 3 1
~~~

## Why totals can be processed as sets

Instead of considering only one total, consider all integer totals in parallel. For a full first row, the first condition is that the sum outside its largest three entries is at most $L$. The second condition says that the three smallest deficits $b-c_i+x_i$ sum to at most 3. At the requested total these are the original two tests.

At position $i$ the reply can be coded as its minimum with

$$
t_i=\min\{c_i,\max(L+1,4-(b-c_i))\}.
$$

For the outside sum, an entry greater than $L$ cannot be outside a successful triple. For the deficit test no value greater than 3 can contribute to a successful triple. Thus the last code represents the whole interval $[t_i,c_i]$. The state retains the three largest first entries capped at $L+1$, the accumulated outside sum capped at $L+1$ and the three smallest deficits capped at 4. Once the outside sum exceeds $L$, all completions fail. For that label the entire remaining range $[0,c_i]$ can be added for each unqueried column. When a new first entry arrives, the outside sum increases by the smaller of that entry and the old third largest. The actual reply is still available to the strategy, including its exact contribution to the residual total.

Use sets of residual totals on which a strategy fails. At a leaf, intersect the totals that admit a pass with those that admit a failure. The totals for each label are obtained by working back from $\{0\}$ at the completed table and taking unions over answers. Adding back an answer interval $[a,w]$ changes a child set $E$ to

$$
E+[a,w]=\{z:\exists x\in E,\ x+a\le z\le x+w\}.
$$

For a prescribed question, **union** over replies after adding them back. This is where the adversary may choose a reply. **Intersect** over questions, since a total is lost only if no query can rescue it. For a prescribed pair the two unions are nested before intersecting over the possible pairs. The second index is fixed before either answer.

With $n$ hidden positions the budget is $n-2$. The ordinary recursion has the same number of rounds and uses singletons, reaching its leaf at $n=2$. The restricted recursion has one fewer round and reaches its leaf at $n=3$. It tries either a singleton followed by a restricted continuation or a pair followed by an ordinary continuation. A larger first batch can be split into one pair and singletons while retaining the one required saving. Shorter paths are allowed. These two recursions suffice by the [round argument](ROUND_GRIDS.md). For every representative the target total survives the restricted loss test, and exactly the singletons in the table avoid ordinary loss. A cheaper tree would also work with six rounds.

## Why finitely many tests suffice

Write $g=b-j$ and $T=\sum_i t_i$. Within each row of the result table at fixed $L$ the codes are constant. The only varying upper limits are $b-d_i$ on the first six positions, with $d_i\in\{0,1,2,3\}$, and $j$ at G. All three trailing capacities have deficit at least 4 before any allocations. Replace

$$
j\longmapsto \min(j,T),\qquad g\longmapsto\min(g,T+3),\qquad b=j+g.
$$

This keeps the setting in the same family. In the tied family $j=3$ is unchanged. For instance the million-unit example becomes $(b,j)=(30,4)$. **Only the game decisions transfer.** Counts of passing and feasible rows generally change.

Every set in the recursion is an expression built from the empty set and $\{0\}$ by unions, intersections and interval additions. Along any path each position is put back at most once. Lower endpoint sums are bounded by $T$. Every possible upper endpoint along such a path has the form

$$
k b + h j + a - d,\qquad 0\le h\le1,\quad 0\le d\le3k,\quad 0\le a\le T.
$$

For the constant $a$, each of the first six positions contributes at most $t_i-1$ when it does not use its variable endpoint. At G the constant contribution is at most $t_G$, including the fixed tie. At H and I the combined excess over their two codes is at most three. The six units saved in the first six positions more than cover that excess. The [solver](ladder_intervals.py) also checks the endpoint budgets along the active expression paths.

Two comparisons are preserved under the replacement. First, any upper endpoint clipped at $T$ is unchanged. Second, it reaches $R=2b-1+r$ before the replacement exactly when it does afterwards, where $r=L+s-1$ lies between 0 and 2. To see the main cases, if a replacement occurs both leading sizes are at least $T+3$. With three or more head terms the upper endpoint reaches the target at both sizes. With just one head term and one G term the comparison depends on $b-j$. With two head terms the remaining comparison involves only the constant and possibly $j$. [Endpt.keep](formal/LadderLimit.lean) checks all cases.

For completeness, the final transport does not assume that the same endpoint wins a minimum at both scales. Let $x$ be an original total in an expression whose lower sums cost at most $l$. The new total $y$ belongs to the new set if $y\ge\min(x,l)$ and every upper endpoint that reached $x$ still reaches $y$. This implication is immediate for the two base sets and passes through union and intersection. For a shift, write $x_0$ for the child total and $l_0$ for the child's lower budget. Given new upper shift $w'$, use the child total

$$
y_0=\max(\min(x_0,l_0),y-w').
$$

The lower bound for $y$ ensures $y_0+a\le y$. An upper endpoint reaching $x_0$ reaches the first term of the maximum after clipping, and reaches the second by applying the parent condition to that endpoint plus the shift. This proves the induction in both directions. [Expr.normalized](formal/LadderLimit.lean) formally proves the result for all expressions satisfying the stated budgets and nonempty answer intervals.

## Reproduction and limits

| $L$ | H, I | G | $T$ | Representatives |
|---:|---|---|---:|---:|
| 1 | 3, 2 | variable | 23 | 460 |
| 2 | 3, 2 | variable | 28 | 700 |
| 3 | 3, 2 | variable | 33 | 990 |
| 3 | 3, 2 | 3 | 32 | 31 |
| 1 | 4, 3 | variable | 23 | 437 |

The representatives comprise 2,420 singletons, 194 classes with one unbounded coordinate and four with both $j$ and $g$ unbounded. Of the 2,618 representatives, 2,587 allow only G and 31 allow G or H. The 993 grid settings and these 2,618 representatives together give **3,599 distinct settings**. This finite union counts the representatives once each, without assigning weights to infinite classes.

Use Python 3.10+ and the standard library from this directory.

~~~sh
python -B ladder_intervals.py --full
python -B ladder_counts.py
python -B check_ladder.py --full --jobs 2
~~~

The first command evaluates every representative. The default without `--full` checks the table layout, coverage and agreement with the 144 stored replays. Internally the program shares repeated operations and uses integer bitsets. All operations are monotone in the widths of the answer intervals. A set empty at the largest representative can be skipped at every smaller representative. This optimization is applied after the mathematical reduction.

The second command computes exact counts for each actual representative using inclusion-exclusion. With the first six entries and variable G coded as above and the fixed tail listed exactly, at most three intervals can have a free value. Each such interval starts above the first slack. For a coded pass subtract all lower bounds from $R$. For each subset of the free coordinates subtract their widths plus one, alternating signs. A nonnegative remainder $z$ with $n>0$ free coordinates contributes $\binom{z+n-1}{n-1}$. With no free coordinates require zero remainder. The same calculation with all nine coordinates free gives the feasible count. Across the 2,618 representatives this gives **276,266,711 passing** in **11,999,719,469,435 feasible** setting–row pairs, calculated without materializing that many rows.

The third command directly replays [144 settings](data/round-ladder.csv) by enumerating rows and partitioning by actual replies. It is substantially slower. All 144 are in the new table, including 12 also in the earlier grid. Count each setting only once.

As an extra check beyond the original range, at $b=16,j=4,s=0,L=1$ direct enumeration found 2,894 passing rows among 9,573,248, with G the unique first question. This setting is already among the 2,618 representatives.

~~~sh
python -B -c "from check_ladder import replay; print(replay(((16,16,15,14,13,13,4,3,2),31,30,45)))"
~~~

**Evidence boundary.** Lean proves the interval-expression transport. The interpretation as the two games, the coding argument, the finite evaluation and the row counts use the written reasoning and Python. The whole family has no end-to-end Lean certificate. [The original nine-column instance](formal/RoundCase9.lean) has a separate Lean proof. Independent review is welcome.
