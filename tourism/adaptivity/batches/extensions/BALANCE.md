# Which questions split the possibilities most evenly? · 哪些问法最均衡？

在一个给定总数的非负整数切片上，把得到相同回信的表归为一类。允许问 $d$ 列时，固定问容量最大的 $d$ 列，同时最小化最大一类、最大两类之和，直到任意前 $k$ 大类之和。这个结论允许比较对象根据回信自适应提问。若还要保证最终判断正确，最均衡的问法可能失效。

## Two objectives

Fix the full integer slice $0\le x_i\le c_i$ with $\sum x_i=R$. Each query returns the value of one position. List the nonempty reply classes by decreasing size and pad with zeros. Write $H_k$ for the sum of the largest $k$ class sizes. The [tree theorem](formal/BalanceCount.lean) compares a largest-capacity prefix with every deterministic tree of budget at most $d$. Its $H_k$ is no larger for every $k$. The competitor need not decide a predicate correctly. The proof uses a [one-step exchange](formal/BalanceStep.lean), followed by induction on the decision tree.

Here is why this is stronger than a statement about just the worst leaf. At fixed total mass the inequalities are precisely majorization. With a uniform prior over feasible rows, standard convexity gives minimum collision probability and maximum entropy of replies. The entropy interpretation needs that prior. The formal statement concerns counts.

## A price of correctness

Consider a synthetic family with $R\ge3$, $p\ge2$ large columns each of capacity at least $2R-1$, a designated column $b$ of capacity $R-1$, and $u\ge2$ unit columns. Use peak ranks $(2,p)$ and inclusive cutoffs $R$ and the sum of the large capacities minus one. The decision is exactly $x_b=R-1$. The minima for certificates, sequential questions, two lists and fixed questions are all one. A capacity-ordered prefix needs $p+1$.

For $1\le d\le p$ the unconstrained optimum asks $d$ large columns. A correct optimum asks $b$ and $d-1$ largest columns. [The price theorem](formal/BalancePrice.lean) and [the family specialization](formal/BalanceSpare.lean) compare all partial sums. When $d<p$ or $u\ge R$, the increase is exactly one for each $1\le k<\binom{R+d}{d}$. The two profiles agree at zero and once all mass is counted. The endpoint $d=p,\ u<R$ can have ties. The checker evaluates it separately.

## Reproduction

Run `python -B check_balance.py --full` here. The finite grid and five controls cover 23,094 slices, 6,098,421 feasible rows and 172,258 budgets. Explicit tree enumeration on small cases is separate from the recursive optimizer. In the constrained family the test includes 8,316 budgets at $R=3$, then 840 budgets at $R=4,\ldots,9$ with unequal large capacities. In the latter group the largest-class comparison has 756 strict increases and 84 ties. Each strict increase is one. The infinite statements use Lean, independently of this program.
