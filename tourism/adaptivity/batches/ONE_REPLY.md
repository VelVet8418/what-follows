# Two batches for every prefix length

This independent extension uses the two-row model and notation of Appendix A of *How many questions can adaptivity save?* Both peak lengths are two. The capacities are positive integers, all bounded integer tables with the given margins are feasible, and a query returns one entire column.

**Claim.** A two-batch plan of cost at most $\min(P,D+1)$ can be constructed in polynomial time in the binary input length. The algorithm does not calculate $D$. For $P\ge5$ it uses [the original constructor](batch_plan.py) unchanged. The argument for shorter prefixes uses Appendix A and the transfer graph lemma.

## What to ask

1. Compute the transfer graph classes, $F$ and $P$. If $P\ge5$, use §16. Otherwise, if $F\le3$, ask every column outside a largest nonedge class and stop. This costs $F\le P$. A decision tree of depth at most one gives a fixed list of the same cost. Thus if $F\ge2$, we have $D\ge2$, and if $F\le1$ the guarantee is automatic.
2. Only $P=F=4$ remains. Try first columns $q$ in order of nonincreasing capacity, breaking ties in input order. Accept the first one for which **every feasible reply** leaves a residual transfer graph with a vertex cover of size at most two. The interval method below makes this test polynomial. If no such column exists, ask the four-column prefix and stop. Indeed $D\le2$ would supply a first column after which at most one query always suffices. Failure to find a column implies $D\ge3$.
3. For an accepted $q$, ask just that column. With its actual answer fixed, compute the residual graph classes. Ask all hidden columns outside a largest class, breaking ties by taking the last largest class in the order returned by the fixed-list solver. This costs at most two further questions. The total cost is at most three, and $F=4$ implies $D\ge2$.
4. Complete the remaining counts greedily and evaluate the two peak tests. The transfer lemma guarantees the same result on every compatible completion.

## Projecting a transfer onto one answer

Fix a first query $q$, a choice of row names, distinct hidden endpoints $i,j$ and passing witnesses $X,Y$ with $i\in X$, $j\notin X$. Orient the move as $x^+=x+e_i-e_j$, where the row currently called $x$ fails before the move. Write $z=x_q$. With reversed row names this means the original reply is $c_q-z$.

Put $I=X\setminus\{q\}$, $N=[m]\setminus(X\cup\{q\})$, $A=[q\in X]$, $B=[q\in Y]$, $p=|I\cap Y|$, $\delta=[j\in Y]$. Write $d=R-u$, $M=c(Y)-v-1-[i\in Y]+[j\in Y]$, $C_k=c_k-[k=i]$ and $Q_J(s)=\sum_{k\in J}\min(c_k,s)$. Appendix A gives exactly the following constraints on the two integers $z,s$.

$$
\begin{aligned}
0&\le z\le c_q,\qquad 1\le s\le\min_{k\in I}C_k,\\
z&\ge s\quad(A=1),\qquad z\le s\quad(A=0),\\
|I|s&\le u-Az\le C(I),\\
1&\le d-(1-A)z\le Q_N(s),\\
\max\{ps,u-Az-C(I\setminus Y)\}
&+\max\{\delta,d-(1-A)z-Q_{N\setminus Y}(s)\}
\le M-Bz .
\end{aligned}
$$

Expand the last line into four inequalities. Each inequality has the form $\gamma z\le f(s)$ for $\gamma\in\{-1,0,1\}$ and integer-valued concave $f$. In particular, the two group totals cannot both contain $-z$. Collecting the bounds gives $l(s)\le z\le h(s)$ with convex $l$, concave $h$ and additional concave inequalities $f(s)\ge0$ for $\gamma=0$. Feasibility at integer $s$ is exactly nonnegativity of the minimum of $h-l$ and these additional slacks. That minimum is concave, so the feasible integers $s$ form an interval.

The integer projection on $z$ also has no gaps. For each feasible $s$ the following endpoint changes by at most one in absolute value on increasing $s$ by one.

| $A$ | $B$ | Endpoint |
|---|---|---|
| 1 | 1 | $l(s)=\max(0,s,u-C(I))$ |
| 1 | 0 | $h(s)=\min(c_q,u-s)$ |
| 0 | 0 | $h(s)=\min(c_q,s,d-1)$ |
| 0 | 1 | $h(s)=\min(c_q,s,d-1,M-\delta-\max(ps,u-C(I\setminus Y)))$ |

The second line uses $|I|=1$. The last uses $p\le1$, since $q\in Y\setminus X$ and $|Y|=2$. Consecutive nonempty integer intervals therefore overlap or are adjacent. Binary search on successive differences locates a maximum of the joint slack. If it is nonnegative, two further binary searches locate the feasible endpoints in $s$. Minimizing $l$ and maximizing $h$ there gives the full reply interval. Each search uses $O(\log(2+\max c_k))$ iterations.

## Choosing a root

For each $q$, collect these intervals for all row orders, endpoint orders and witness pairs. Reflect $[a,b]$ to $[c_q-b,c_q-a]$ after a row reversal. Partition the feasible original reply range at all left endpoints and one past each right endpoint. The residual transfer graph is constant on each resulting integer interval. An edge is present if at least one of its witness intervals is active.

For an empty graph no further query is needed. Otherwise select an edge and try either endpoint as part of the cover. All edges missing that endpoint must be absent or have a common vertex. This test is necessary and sufficient for a cover of size at most two. The constructor keeps the first successful root and recomputes its second list only on the observed branch.

There are $O(m^6)$ witness choices including all roots, each requiring linear work per search step. Each interval gives two events. Sorting and scanning the current edge set at each change costs $O(m^6\log m+m^8)$ operations. Including the searches, an upper bound is $O(m^7\log(2+\max c_k)+m^8)$ arithmetic operations on numbers of polynomial bit length. The test never loops over all possible counts. Using a cover limit of one instead also decides whether a depth-two tree exists. The optional diagnostic in the code implements this variant separately.

## Running the supplement

Place [all_prefix_plan.py](all_prefix_plan.py) and [check_all_prefix_plan.py](check_all_prefix_plan.py) next to [batch_plan.py](batch_plan.py), with [frontier.py](../frontier.py) one directory above. Python 3.10 or later and the standard library suffice. The [existing input and transcript conventions](BATCH_PLAN.md) apply. Python uses zero-based indices. JSON uses one-based indices. For $P=0$ the CLI returns a null pivot and the decision immediately. For $P\le4$ the configuration field is null and the first list is authoritative.

For an example take capacities $(4,3,2,2,1)$, first-row total $3$, strict caps $2,5$. Here $P=F=4$ and direct recursion gives $D=3$. The constructor asks column 2 first.

| First reply | Final list in one-based indices | Pass exactly when |
|---|---|---|
| 0 or 1 | 3 and 4 | One of their replies equals 2 |
| 2 | 1 | The reply equals 0 |
| 3 | Empty | Always |

```python
from all_prefix_plan import Problem, construct

plan = construct(Problem((4, 3, 2, 2, 1), 3, 2, 5))
assert plan.first_batch == (1,)
assert plan.second_batch({1: 0}) == (2, 3)
assert plan.second_batch({1: 2}) == (0,)
assert plan.decision({1: 2}, {0: 0}) is True
assert plan.decision({1: 2}, {0: 1}) is False
assert plan.decision({1: 3}) is True
```

Save `{"c":[4,3,2,2,1],"R":3,"u":2,"v":5}` as `case.json`, `{"2":2}` as `first.json` and `{"1":0}` as `last.json`. The following commands show the first list, the final list, and the resulting decision.

```sh
python -B all_prefix_plan.py --input case.json
python -B all_prefix_plan.py --input case.json --answers first.json
python -B all_prefix_plan.py --input case.json --answers first.json --second-answers last.json
python -B check_all_prefix_plan.py
```

The five-column instance in §9, with capacities $(4,3,3,2,1)$, $R=5$, $u=4$ and $v=5$, exercises the four-column fallback. The default seven-column instance exercises delegation to the original constructor.

## Scope of checks

The deterministic test generates 66 settings. It checks 487,836 choices of orientation, endpoints, first column and witnesses against direct enumeration, including 42,428 with nonempty reply intervals. It compares 994 residual graphs against actual transfers and the existing separator. Grouping whole tables by observed values independently determines the fixed costs, sufficient prefixes, feasible first columns and shortest final lists for the short cases. Exact tree recursion checks the budget.

| Prefix length | Settings | First-reply branches | Rows across settings |
|---|---:|---:|---:|
| $P\le4$ | 57 | 1,250 | 3,001 |
| $P\ge5$ | 9 | 707 | 3,595 |

For long prefixes the checks also require the new constructor to return the same plan as the original. Separate tests exercise invalid replies, CLI index conversion, a constant decision and capacities scaled by $10^{60}$. These checks passed with Python 3.12.4. The extension relies on the mathematical argument above and has no Lean verification.
