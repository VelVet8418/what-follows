# Independent check of all 1,136 fixed lists

The [second program](check_fixed.py) verifies both the fixed cost and the particular omitted months in every row of [the results](portfolio.csv). It reads the original extract, reconstructs eligibility and thresholds, and imports no project code. It shares the mathematical idea of testing one-night transfers. It computes a closed maximum for each candidate transfer and checks omitted sets directly.

**All lists passed.** Among 74,976 pairs of months, 63,078 admitted a transfer changing the answer. For each of those pairs the program built and checked two complete tables. It checked every reported omission and ruled out all 133,232 candidate sets omitting exactly one more month. The exercise concerns lists chosen before seeing current splits. It does not assess actual collection costs.

## Why testing pairs is enough

Consider a fixed list of observed columns. Join two omitted months if a feasible transfer of one night between them in one row, with the reverse in the other, can change the decision. An edge makes that list insufficient. Conversely, any two completions with the same observed answers can be joined by transferring one unit at a time from a surplus column to a deficit column. Each move respects the bounds and reduces the remaining surplus. Opposite answers imply some move changed the decision. Thus an omission is allowed exactly when it contains no edge.

If a proposed omission works and every set omitting one more month contains an edge, no larger omission can work. Twelve months make this direct check small.

## A closed test for a transfer

Let the first row $x$ have total $R$ and capacities $c$. Write $y=c-x$. Passing requires top-two sums strictly above $u$ and $v$. Orient a change from no to yes. Try each row as a failed row and both directions on the given pair. Suppose $x$ fails before moving one unit from $j$ to $i$.

**Step 1.** A pair newly exceeding $u$ must include $i$ and exclude $j$. Try every partner $l$. Before the move its entries are $t,u-t$ and their sum is exactly $u$. The remaining indices $O$ include $j$ and have total $D=R-u\ge1$. Every entry there is at most $s=\min(t,u-t)$, since otherwise one pair already exceeds $u$.

Define $H_A(z)=\sum_{k\in A}\min(c_k,z)$ and let $b$ be the smallest nonnegative integer with $H_O(b)\ge D$. If this fails even at full capacity, skip the partner. The feasible integers are precisely

$$
\max(b,u-c_l)\le t\le\min(u-b,c_i-1).
$$

Indeed $b\ge1$ and $c_j>0$, so a unit can be reserved at $j$ before filling the other $D-1$ units. The upper limit leaves one space at $i$.

**Step 2.** Choose which of $i,l$ belong to a witnessing pair for $y$ after the move. They contribute an affine term $B(t)$ assembled from $c_i-1-t$ and $c_l-u+t$. Its slope is −1, 0 or 1. Let $W\subseteq O$ supply the remaining places, and write $K=D-\mathbf{1}_{j\in W}$. The largest achievable sum on the chosen pair is

$$
B(t)+\sum_{k\in W}c_k-\max\{0,K-H_{O\setminus W}(s)\}.
$$

To see this, reserve the unit at $j$ and fill outside $W$ first. At least $\max(\mathbf{1}_{j\in W},D-H_{O\setminus W}(s))$ units must start in $W$, and this minimum is attained. The transfer removes one from $W$ exactly when it contains $j$.

Try both possible memberships of $j$. For each choice use the largest remaining capacities for $W$. Swapping a selected smaller capacity for a larger one adds their difference to the sum while increasing the penalty by at most that difference.

**Step 3.** For $A=O\setminus W$, let $p$ be the least integer level at which $H_A$ reaches $\min(K,\sum_{k\in A} c_k)$, capped at $\lfloor u/2\rfloor$. The clipped term $\min(K,H_A(\min(t,u-t)))$ grows by at least one per integer step up to $p$, stays flat through $u-p$, and then decreases by at least one per step. Adding $B$ therefore leaves a maximum at $p$ for nonpositive slope, or $u-p$ for positive slope. Clip that candidate to the feasible interval. This one evaluation decides if the chosen pair can exceed $v$.

The function `level` finds each least level by removing saturated capacities in ascending order. The search never iterates through possible counts.

## Reproduction

Place the script next to the results and run `python -B check_fixed.py`. Alternatively supply the tourism directory and the results file as positional arguments. Python 3.10 or later suffices. The script uses one process and the standard library.

- For sorted positive capacities at most four, dimensions three through six and total at most 13, the program enumerates 26,812 full rows with both group totals positive. It compares 102,636 directional threshold settings against the best complementary peak observable by direct moves. The test rejects the exact maximum as a strict threshold and accepts one less whenever a move exists.
- A second test with dimensions three through five, capacities at most three and total at most nine groups all feasible rows by their actual answers to each fixed list. Across 1,420 threshold settings it checks 28,664 lists against the graph criterion.
- The portfolio run verifies the entire cohort independently of the advertised F values. For the supplied order the SHA-256 of the graph rows is `5c403d6cd8204229c7c642320bdc158a98909d1352ee7519c73808e247cc0b9a`.

AI-assisted research check, 20 December 2026. This is a computational replication with a mathematical argument. It has not received peer review.

## Appendix. Extension to arbitrary ranks

This deduction concerns the original margins before any columns have been revealed. The two-month program above uses its own argument and does not call this extension. The optional [small-table check](check_ranks.py) below is separate.

Let $2\le h,k<m$. Consider the same directed move. The first row must cross its rank-$h$ cap $u$. The other must exceed its rank-$k$ cap $v$ after the move. A newly successful $h$-set $X$ must contain $i$ and exclude $j$, and its original sum must be exactly $u$. Enumerate these $X$. Put $O=[m]\setminus X$, $D=R-u$, and $b_t=c_t-\mathbf{1}_{t=i}$ on $X$. Write $b(S)=\sum_{t\in S}b_t$. Skip cases with $D<1$, $D>\sum_{t\in O}c_t$, or $M=b(X)-u<0$.

A separating integer level $s$ puts every original entry on $X$ in $[s,b_t]$ and every entry on $O$ in $[0,\min(c_t,s)]$, with a unit reserved at $j$. Such a level exists for every crossing because $X$ was already a maximizing set. Conversely these bounds, with totals $u,D$, suffice. The exact interval of levels is

$$
L=\min\{s\in\mathbb Z_{\ge0}:H_O(s)\ge D\},\qquad
H=\min\{\lfloor u/h\rfloor,\min_{t\in X} b_t\}.
$$

Skip $L>H$. For each size-$k$ witness for the second row, let $q$ be its number of positions in $X$, let $W$ be its positions in $O$, and set $e=\mathbf{1}_{j\in W}$. Enumerate feasible $q,e$ only.

- For the part inside $X$, if $S$ is the set of $q$ positions, the mass on $S$ in the first row can be as low as $\max(qs,u-b(X\setminus S))$. Fill the other positions first after assigning every position its lower bound. The largest complementary contribution is therefore $\min(M,b(S)-qs)$. Take the $q$ largest $b_t$ and denote their sum by $P$.
- For the part outside $X$, include $j$ in $W$ exactly when $e=1$. Fill the $k-q-e$ remaining positions with the largest capacities in $O\setminus\{j\}$. The exchange argument in Step 2 applies unchanged. Put $A=O\setminus W$ and $K=D-e$.

Both maxima can be attained together because the two parts have separate totals. The exact best complementary contribution at level $s$ is

$$
G(s)=\min(M,P-qs)+\sum_{t\in W}c_t-K+\min(K,H_A(s)).
$$

For $q=0$ use $H$. For $q>0$ extend this expression to real $s$. Let $p$ be the first nonnegative real level at which $H_A$ reaches $\min(K,\sum_{t\in A}c_t)$ and $r$ the $q$-th largest capacity in $A$, or zero if there are too few. A continuous maximizer on $[L,H]$ is obtained by clipping $z$ to that interval, where

$$
z=\max\{(P-M)/q,\min(p,r)\}.
$$

Indeed the first term of $G$ has slope zero until $(P-M)/q$ and slope $-q$ afterwards. The last term is nondecreasing and has slope at least $q$ before $\min(p,r)$ and at most $q$ afterwards on each linear piece. Hence $G$ is nondecreasing up to $z$ and nonincreasing afterwards. Check the floor and ceiling of the clipped candidate. Rational arithmetic suffices. A value greater than $v$ for any tested choice gives the required transfer.

This removes enumeration of the second row’s witness sets for a given $X$. There can still be $\binom{m-2}{h-1}$ choices of $X$. The argument does not bound this by a polynomial when the first rank varies.

Run `python -B check_ranks.py` for the separate comparison with direct enumeration. It covers 34,290 directed settings with three to five positions, sorted positive capacities at most three, total capacity at most ten, both ranks from two to one below the dimension, all positive row totals with positive complements, and $h\le u<R$. It tests the maximum complementary sum after an actual crossing, including the case in which no crossing exists. These finite checks do not establish the general deduction by themselves.
