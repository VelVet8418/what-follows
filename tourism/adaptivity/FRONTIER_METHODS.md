# Checking fixed lists, adaptive depth and certificates

Use Python 3.10 or later beside [frontier.py](frontier.py) and [test_frontier.py](test_frontier.py). Both files use the standard library and work offline.

~~~sh
python -B frontier.py
python -B -m unittest -v test_frontier
python -B frontier.py --saarland ../saarland.json
~~~

For the last command supply the path to the tourism snapshot if it sits elsewhere. The command reads the two published tables and recomputes the caps from the baseline. It reports $F=11$, $P=11$, $C(x)=3$ and the sole shortest certificate $\{6,7,8\}$. The [separate adversary for the snapshot](../WORST_CASE.md) proves $D=11$. Exact tree enumeration would branch on individual guest-night counts and is unnecessary here.

The first command checks the seven-column example in the [proof](ADAPTIVITY.md). Its fixed-list minimum is five, its adaptive depth is three and the supplied passing row has a unique shortest certificate $\{1,4\}$. The only optimal first question is month 1.

For another small example put this object in a file named `example.json` and run `python -B frontier.py --input example.json --depth`.

~~~json
{"c":[3,2,2,1],"R":3,"u":2,"v":3,"h":2,"x":[1,2,0,0]}
~~~

The field `x` is optional and requests certificates for that table. The rank `h` defaults to two. Set `h_y` to use a different peak length in the second row. Here $F=D=2$ and $P=3$, where $P$ denotes the minimum sufficient prefix in decreasing order of column totals, ties in input order. The two months with total two form a shortest fixed list. Use `--two-rounds` to calculate the minimum worst-case cost of two batches. Omit both `--depth` and `--two-rounds` for large counts. The CLI prints one-based indices. Python calls use zero-based indices.

~~~python
from frontier import Problem, adaptive, fixed, separator, two_rounds

p = Problem((4, 3, 3, 2, 1), 5, 4, 5)
assert fixed(p)[0] == 4
assert two_rounds(p)[0] == 4
assert adaptive(p)[0] == 3
assert fixed(p, {1: 0})[0] == 3
no, yes = separator(p, 0, 2, {1: 0})
assert not p.decision(no) and p.decision(yes)
~~~

## Fixed lists in polynomial time for each fixed rank

Here is a way to test one edge of the [transfer graph](ADAPTIVITY.md) without iterating over all possible replies. A successful test produces a pair of opposite tables.

Try both row names and both transfer directions. Write the failing row at a zero endpoint as $z$ and the same row at a one endpoint as $w=z+e_i-e_j$. For any witnessing set $X$ of $h$ columns for the first row at $w$, we must have $i\in X$, $j\notin X$ and $z(X)=u$. Here $z(X)$ denotes the sum over $X$. Select a witness $Y$ of $h$ columns for the second row at $w$, with overlap allowed. Enumerate these choices of $X,Y$.

Write $O$ for the complement of $X$, $d=R-u$ and $s$ for a separation level between the entries of $z$ on $X$ and those on $O$. An edge with these witnesses exists precisely when some integer $s\ge1$ admits

| Columns | Lower bound for $z_k$ | Upper bound for $z_k$ | Required sum |
|---|---:|---:|---:|
| $X$ | $s$ | $c_k-[k=i]$ | $u$ |
| $O$ | $[k=j]$ | $\min(c_k,s)$ | $d$ |

and

$$
z(Y)\le B=c(Y)-v-1-[i\in Y]+[j\in Y].
$$

Brackets denote indicators. Necessity follows by taking $s$ to be the minimum entry on $X$. Every entry off $X$ is at most that minimum, since $T_h(z)\le u=z(X)$. The donor is positive. The inequality is the second-row test at $w$. Conversely the bounds give a feasible transfer, $T_h(z)=u$, and both witnesses at $w$.

Reject $d<1$ or $u>c(X)-1$. Search the integer interval

$$
1\le s\le\min\big(\lfloor u/h\rfloor,\min_{k\in X}(c_k-[k=i])\big).
$$

An empty interval fails. The remaining total-capacity condition is $\sum_{k\in O}\min(c_k,s)\ge d$. When it holds, the least possible $z(Y)$ equals

$$
\begin{aligned}
L_X(s)&=\max\big(s|X\cap Y|,\ u-\sum_{k\in X\setminus Y}(c_k-[k=i])\big),\\
L_O(s)&=\max\big([j\in Y],\ d-\sum_{k\in O\setminus Y}\min(c_k,s)\big),\\
L(s)&=L_X(s)+L_O(s).
\end{aligned}
$$

In each group the selected positions must meet their lower bounds and absorb whatever the unselected positions cannot hold. Both bounds are attained jointly by starting at the lower bounds and filling unselected positions first.

Each of $L_X,L_O$ is convex in the real variable $s$. The minimum of the two concave functions $\sum_{k\in O}\min(c_k,s)-d$ and $B-L(s)$ is concave. Its forward differences at consecutive integers are nonincreasing, so binary search finds an integer maximum. A nonnegative maximum gives the desired pair.

Testing every pair requires at most $O(m^{2h+2}\log(2+\max c_k))$ arithmetic operations for fixed $h$. There are $O(m^2)$ pairs, $O(m^{h-1})$ choices of $X$, $O(m^h)$ choices of $Y$ and linear work per search step. The integers have polynomial bit length in the input. The implementation needs only tests against one representative of each equivalence class found so far. This complexity statement concerns $F$ and the prefix length $P$.

For different ranks, enumerate $X$ and $Y$ with the corresponding sizes $h_x$ and $h_y$. The exponent of $m$ becomes $h_x+h_y+2$. The same substitution applies to the separate top lists and demands below. When the roles of the rows are exchanged, the ranks follow their rows.

### After a first batch

The endpoints $i,j$ must be hidden. Keep enumerating witnesses over all positions. For each fixed entry subtract its value from its group's required sum, and also from $B$ if the entry lies in $Y$. Apply the formulas to the remaining positions, using the number of remaining positions in $X$ in the upper bound on $s$. At least $i$ remains. A disclosed entry on $X$ puts an upper bound on $s$ and one on $O$ puts a lower bound on $s$. This gives $F(S,a)$ for any feasible batch $S$ with answers $a$.

The [two-batch solver](frontier.py) starts with the option of an empty first list, which costs $F$. For each shorter first list, take the worst residual fixed cost over feasible replies and add the first-list length. Lists with the same multiset of capacities are equivalent by relabeling. Every first list shorter than $F$ leaves at least one mixed branch, so its cost is at least its length plus one. This justifies stopping when longer lists cannot improve the best cost. The solver returns one optimal first batch. An empty list in that field means that asking everything required in the second batch already attains the optimum. The outer enumeration can be expensive because it branches on actual counts.

## Deciding when a tree may stop

After observations retain the hidden capacities, residual first-row total $r$, residual second-row total $r'$ and the largest $h$ disclosed entries in each row. Pad shorter lists with zeros. The state suffices because the undisclosed rows are complementary and the two peak sums use only those disclosed values. Let $a(k),b(k)$ be the sums of the $k$ largest disclosed entries of the respective rows.

**Is every completion positive?** For each row separately, fill its hidden total as evenly as the capacities permit. Saturate capacities below the common integer level, then divide the remaining units as evenly as possible. This minimizes each row's peak, as proved by integer water filling in [the published-table audit](../QUESTIONS.md). For completeness, at any integer threshold $t\ge0$, the hidden excess $\sum_j(z_j-t)_+$ is at least $\max(0,r-\sum_j\min(c_j,t))$. The balanced allocation attains equality for every integer $t$. Using $T_h(x)=\min_{t\in\mathbb Z_{\ge0}}\{ht+\sum_j(x_j-t)_+\}$ gives the claim after adding the fixed disclosed entries. Both separate minima must exceed their caps. Different minimizing tables cause no difficulty.

**Is any completion positive?** Choose hidden witness subsets $U,V$ of at most $h$ columns each. The extra required masses are

$$
\alpha=\max(0,u+1-a(h-|U|)),\qquad
\beta=\max(0,v+1-b(h-|V|)).
$$

For this pair a simultaneous witness exists exactly when

$$
\alpha\le\min(r,c(U)),\qquad
\beta\le\min(r',c(V)),\qquad
\alpha+\beta\le c(U\cup V).
$$

These are necessary by counting. For sufficiency place the two required masses first, using the disjoint parts of $U,V$ before the intersection. The last inequality and the two separate capacity bounds leave enough shared space. Fill the residual totals freely. All steps preserve integrality. Taking a witness of fewer than $h$ positions is valid because all entries are nonnegative.

If the state is mixed, try each distinct remaining capacity as the next question. A column with capacity $c_j$ admits exactly the integer replies between $\max(0,r-\sum_{\ell\ne j}c_\ell)$ and $\min(r,c_j)$, with the sum taken over remaining columns. Minimize one plus the maximum child depth. The solver caches states, skips equivalent first choices and stops exploring a choice when it cannot improve the best depth. This is an exact finite recursion. It can grow rapidly even for moderate margins.

For an observed table the certificate routine tests subsets in increasing size with the same stopping criteria. This search can be exponential in the number of months.

## Independent finite checks

The test oracle enumerates the full Cartesian product of allowed column values and filters by row sum. It computes peaks by enumerating all $h$-subsets. For each observation mask it groups complete tables by their actual replies. This checks all three possible stopping outcomes, every shortest certificate, the fixed optimum, the prefix length and the edge tests. A separate minimax recursion keeps the surviving tables and named columns explicitly and tries every next question.

The small grid uses nondecreasing capacities in $1,\ldots,3$ for three months and in $1,2$ for four and five months. It checks every positive pair of row totals, $2\le h<m$ and each combination of caps drawn from the attainable peak sums plus zero. These choices cover the possible strict threshold labels in this grid. The grid contains 1,412 parameter settings and 20,539 feasible rows counted across settings. The tests also examine all 334 feasible rows of the seven-month example, other specified instances and several larger members of the constructed family.

For four selected instances the test oracle separately enumerates the first list, all its feasible reply groups and every possible second list until it finds the shortest one for that reply group. It compares the resulting two-batch cost with the solver. Additional checks cover differing ranks, the strictly positive example and the first three members of the [two-batch family](CHALLENGE.md). These checks complement the proofs.
