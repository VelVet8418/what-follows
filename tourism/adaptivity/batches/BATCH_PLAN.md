# Choosing two batches without computing the optimal adaptive depth

For the [two-month model](BATCH_PROOF.md), let $P$ be the length of the shortest sufficient prefix when columns are sorted by nonincreasing total, breaking ties in input order. The constructor [batch_plan.py](batch_plan.py) applies when **$P\ge5$**. It returns a first list $S$ and computes the final list $Q(a)$ on demand from the first replies $a$. Its cost satisfies

$$
|S|+\max_{\text{feasible }a}|Q(a)|\le\min(P,D+1),
$$

where $D$ is the optimal worst-case depth with fully adaptive queries. Both choosing the first list and processing any given reply take polynomial time in the binary input length. The procedure never needs to know $D$. Its guarantee uses the [proof draft](BATCH_PROOF.md), especially Sections 2, 5 and 6.

This is a cost guarantee for the constructed plan. The seven-month example below has an even cheaper two-batch plan. For $P<5$ the script reports the prefix length and stops. The [exact solver](../FRONTIER_METHODS.md) is available for small instances.

## Constructing the lists

Write $i$ for the column at position $P$, $E$ for the preceding columns, and $L$ for the remaining columns. The [proof draft](BATCH_PROOF.md) uses lowercase $p$ for the prefix length. There is at least one column in $L$ because the last entry follows from the margins.

1. Compute $P$ using `fixed` in [frontier.py](../frontier.py).
2. Look for a normal configuration as described below. If there is none, ask the entire prefix in the first batch and finish.
3. Given any configuration, choose either member $b$ of its pair $W$. Ask $S=E\setminus\{b\}$. The script takes the first configuration found and the first member of its pair.
4. Given the first replies, try the final lists $\varnothing,\{b\},\{i\},\{b,i\}$ in that order. Use the first that meets every decision-changing transfer edge consistent with those replies. This is a fixed-list test for that **whole branch**. It is performed before either of the remaining answers is seen.
5. After receiving all requested replies, fill the hidden first-row counts in input order, assigning as much as possible up to each capacity until the residual total is exhausted. Evaluate the decision on this completion.

A transfer edge joins two hidden columns if there are two compatible tables of opposite decisions differing by one unit moved between these columns and the reverse move in the other row. A list missing an edge cannot determine the decision. Conversely, completions agreeing on a list are connected by transfers among unasked columns. Move one unit from any entry above its target to one below until they agree. A list meeting every edge therefore makes all completions agree in decision, justifying the last step.

In step 4, the only hidden columns are $b,i$ and $L$. Prefix sufficiency excludes edges internal to $L$. Thus it suffices to call `separator` with the **actual first replies** on pairs from $b$ or $i$ to $L$ and, when needed, on $\{b,i\}$. The final list is always at most two columns.

### One integer endpoint per choice

Try both row orders. For the row currently named first let $R'$ denote its total, $U$ its cap plus one, and $V$ the other cap plus one. For the original row order these are $R,u+1,v+1$. For the reversed order they are $\sum_j c_j-R,v+1,u+1$.

For each $a\in E$ and two-element set $W\subseteq E\setminus\{a\}$, write $J=R'-U$, $K=\sum_{j\in W}c_j-V$ and $g=P-4$. Skip if $J<0$ or $K<0$. The companion entry must equal $\alpha=U-1-t$. The constraints $\alpha\ge t\ge1$, $\alpha\le c_a$ and $t+1\le c_i$ are equivalent to

$$
\max(1,U-1-c_a)\le t\le
\min\left(c_i-1,\left\lfloor\frac{U-1}{2}\right\rfloor\right).
$$

Skip an empty interval. By equation (1) in the proof, it remains to test

$$
J\le gt+\sum_{\ell\in L}\min(c_\ell,t)-1+\min(K,2t).
$$

The right side is nondecreasing in $t$. Its largest value on the interval occurs at the upper endpoint, so one integer test suffices. The constructor only tests existence. It does not assume that inequalities proved under the stronger hypothesis $D\le P-2$ hold on other instances.

### Why the guarantee holds without a depth calculation

If $D\le P-2$, the proof gives $D=P-2$, existence of a normal configuration and the same pair $W$ for every normal configuration. Either choice of $b$ works. On each feasible branch at most one of $b,i$ is needed, so the plan costs at most $P-1=D+1$.

Otherwise $P\le D+1$. In the absence of a configuration the cost is $P$. When a configuration exists we always ask at most $P-2$ columns followed by at most two, again costing at most $P$. This covers all cases for $P\ge5$.

### Time and arithmetic

Let $m$ be the number of columns and $C=\max_j c_j$. With two-month peaks the [transfer test](../FRONTIER_METHODS.md) costs $O(m^4\log(2+C))$ arithmetic operations per pair. Computing the prefix via `fixed` takes at most $O(m^6\log(2+C))$. The configuration search takes $O(m^3)$ more operations, including computing the tail sum once per row order and companion. One call to `second_batch` uses at most $2|L|+1$ transfer tests, or $O(m^5\log(2+C))$ operations. The `decision` method recomputes the branch for validation. A fresh command invocation also reconstructs the initial plan.

All counts, capacity tests, threshold calculations and divisions use integers. The intermediate numbers have bit length polynomial in the input length, including the cap bit lengths. The bound concerns one actual transcript. Expanding all possible first replies would be a different computation and may require exponentially many branches.

## Running the script

Use Python 3.10 or newer in this directory. The only local dependency is [../frontier.py](../frontier.py). JSON column numbers are **one-based in the original input order**. All supplied answers are counts of the original row $x$, even when `configuration.row` is `"y"`.

The default is the seven-month example. An equivalent `seven.json` contains

```json
{"c":[4,3,3,2,2,1,1],"R":6,"u":5,"v":5}
```

Here `u,v` are strict caps. Optional `h,h_y` must both denote two-month peaks. Extra input fields such as `x` do not provide replies. Use a separate JSON object for each batch, with the requested column numbers as keys. For example `first.json` may contain `{"1":4,"3":0,"4":0}` and `second.json` may contain `{"5":2}`.

```sh
python -B batch_plan.py --input seven.json
python -B batch_plan.py --input seven.json --answers first.json
python -B batch_plan.py --input seven.json --answers first.json --second-answers second.json
```

The first command reports `P`, the original column number `pivot` at that position, the configuration or `null`, and `first_batch`. The next command adds `second_batch`. An empty list includes the decision immediately. Otherwise supply the requested answers with `--second-answers` to obtain `decision`. Missing or extra columns, duplicate JSON keys, noninteger counts, counts outside their bounds and inconsistent totals are rejected.

For the default instance $P=5$ and the first list is $[1,3,4]$. Among its 50 feasible first replies, 48 already determine the answer. The only two needing a final query are shown below.

| First replies in order $1,3,4$ | Final column | Pass exactly when |
|---|---:|---|
| $0,3,0$ | 2 | $x_2=3$ |
| $4,0,0$ | 5 | $x_5=2$ |

The worst-case cost is four. For this instance $D=B_2=3$ by the [seven-month argument](../ADAPTIVITY.md).

### Saarland

```sh
python -B batch_plan.py --saarland ../../saarland.json
python -B batch_plan.py --saarland ../../saarland.json --answers sa-first.json
python -B batch_plan.py --saarland ../../saarland.json --answers sa-first.json --second-answers sa-second.json
```

The snapshot option reconstructs the margins and the strict caps $443043,137871$ by integer division from the two published tables. It uses no published values as automatic answers. For the published 2025 first row, the corresponding `sa-first.json` and `sa-second.json` are

```json
{"8":229018,"6":221739,"5":195133,"10":197506,"9":191062,"4":161546,"11":138467,"3":143499,"12":128160}
```

```json
{"7":201006,"2":96333}
```

Here $P=11$. The first list has nine columns, the final list is $[7,2]$, and the result is true. Although a [short certificate](../../QUESTIONS.md) exists at the published table, the second list must work for every possible reply consistent with the first list. The [worst-case lower bound](../../WORST_CASE.md) gives $D=11$.

### Python interface

Python uses **zero-based** indices in input order.

```python
from batch_plan import Problem, construct

plan = construct(Problem((4, 3, 3, 2, 2, 1, 1), 6, 5, 5))
assert plan.first_batch == (0, 2, 3)
answers = {0: 4, 2: 0, 3: 0}
assert plan.second_batch(answers) == (4,)
assert plan.decision(answers, {4: 2}) is True
assert plan.decision(answers, {4: 1}) is False
```

## Replaying the checks

```sh
python -B -m unittest -v test_batch_plan
```

The [small-table tests](test_batch_plan.py) enumerate actual rows, compute both peaks by trying all pairs, and find the shortest prefix by grouping rows on observed values. They read normal configurations directly from feasible allocations and the possible move back into the tail. A separate minimax recursion retains the surviving rows and unqueried column names. For each feasible first reply the tests compare the final list with the first sufficient option by grouping all compatible rows, then check every resulting decision. The Saarland test uses the bundled [snapshot](../../saarland.json).

The six-column grid takes every nondecreasing capacity vector in $\{1,2\}^6$, every positive pair of complementary row totals and all strict caps from zero through one less than the sum of the two largest capacities. Among 794 settings, 108 have $P\ge5$. These include four without a normal configuration. The 108 settings cover 10,216 compatible rows counted across settings and 2,996 first-reply branches. Other tests include permuted columns, reversed rows, negative caps, both possible omissions from $W$, integers above $10^{50}$, invalid inputs and the published and modified Saarland tables. The finite checks supplement the proof.
