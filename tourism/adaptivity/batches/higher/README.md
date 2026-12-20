# Two batches for arbitrary peak lengths

For two rows with known margins, suppose each query reveals a whole column. A sequential strategy can choose its next question after every answer. A two-batch strategy sends a fixed list and uses its answers to choose one final list. Either list can be empty. Cost is the worst-case number of columns asked, with every question charged.

Let $D$, $B_2$ and $F$ denote the optimal deterministic costs for sequential questions, two batches and one fixed list, respectively. The two tests ask whether the sums of the largest $h$ and $k$ entries of the respective rows reach their prescribed integer thresholds. Both must pass. Assume $2\le h,k<m$, positive integer column totals and all nonnegative integer tables consistent with the margins.

**Theorem.** For $r=\max(h,k)$ we have

$$
D\le B_2\le \min(F,D+r-1).
$$

The first inequality follows by asking the questions of each batch in order. A sufficient fixed list gives $B_2\le F$.

For the remaining bound, sort columns by nonincreasing capacity, breaking ties arbitrarily. Let $P$ be the length of the shortest sufficient prefix in this order. The [general prefix theorem](../../general/README.md) gives $P\le D+r$. If $P<D+r$, asking the prefix already costs at most $D+r-1$. The two notes below cover equality.

| Case when $P=D+r$ | Strategy | Cost |
|---|---|---:|
| [$P<h+k$](SHORT_PREFIX.md) | A fixed list attains the sequential optimum. For $D\ge2$ ask columns $r+1,\ldots,P$. | $D$ |
| [$P\ge h+k$](LONG_PREFIX.md) | Choose $b$ among the first $h+k-1$ columns. Ask the first $P-1$ except $b$, then ask either $b$ or $P$ according to the replies. | $D+r-1$ |

In the short case the proof also characterizes equality in the prefix bound at depths at least two. In the long case a change of decision caused by moving one unit between column $P$ and a later column tells the strategy when it may leave $b$ unobserved. Both notes establish query bounds. They give no time bound for computing a strategy from the inputs.

[Lean verification of the short case](formal/SHORT_FORMAL.md) covers $P<h+k$. The general long case is a written argument with [finite checks and an internal review](../higher_review/REVIEW.md). The conclusions concern exact deterministic queries in the specified integer model.
