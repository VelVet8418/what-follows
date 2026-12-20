# Two extra questions in two batches for two peaks of rank three

Proof draft for independent checking, 20 December 2026.

Let $q\ge2$ and $t\ge3$. Take the capacity sequence

$$
c=(6,6,5,5,3,\underbrace{2,\ldots,2}_{q},
                   \underbrace{1,\ldots,1}_{t}).
$$

The first row $x$ ranges over all integer choices $0\le x_i\le c_i$ of total $R=11$. The second row is $y=c-x$. A table passes when

$$
T_3(x)\ge11,\qquad T_3(y)\ge15 ,
$$

where $T_3$ sums the three largest entries. Each question reveals a column. Write $D$ for optimal deterministic worst-case depth, $B_2$ for optimal worst-case cost with a fixed first list and a single follow-up list chosen from its answers, and $F$ for the cost of one fixed list.

**Proposition.** We have

$$
D=q+3,\qquad B_2=F=q+5.
$$

In particular $(6,6,5,5,3,2,2,1,1,1)$ gives $D=5$ and $B_2=7$. Taking $t=3$ and $q=m-8$ gives this loss of two for every $m\ge10$, with $D=m-5$ and $B_2=m-3$.

## Passing tables

Put $A=\{3,4\}$, $B=\{1,2\}$, $g=5$. Let $O$ be the $q$ columns of capacity two and $L$ the $t$ columns of capacity one. The complete list follows. All unmentioned first-row values are zero.

| Positive columns | First-row values |
|---|---|
| $A$ and $j\in O\cup L$ | $5,5$ on $A$ and $1$ at $j$ |
| $A$ and $j\in O$ | $4,5$ in either order on $A$ and $2$ at $j$ |
| $i,g,j$ for $i\in B$, $j\in O$ | $6,3,2$ respectively |

Indeed the two required sums add to 26, exceeding the sum 25 of the five largest capacities. The first row must be supported on exactly three columns since its threshold is its total, and these three must be disjoint from a second-row witnessing triple. With fewer than two positive columns among the first five, the first-row sum is at most $6+2+2=10$. With all three there, the three largest complementary capacities outside the support sum to at most $6+6+2=14$.

Thus exactly two members of the support are among the first five. If their capacities sum to $s$, then $s+2\ge11$ and $25-s\ge15$. The only possible pairs are $A$, with $s=10$, and $\{i,g\}$ for $i\in B$, with $s=9$. This gives the table, and each listed assignment passes.

## A required query

If at most $q+4$ columns have been asked, at least $t+1\ge4$ are hidden. On a passing input, each positive position with value at least two must then have been queried before a correct decision can be made. Otherwise a zero position is hidden too. Moving a unit from the hidden positive to that zero preserves every answer and gives four positives, making the first row fail.

## Sequential cost

Ask $g$. If its value is positive, ask $B\cup O$ and check the last line of the table. Otherwise ask $A$.

* With $x(A)=10$, ask $B$ and accept exactly when both entries are zero. The remaining unit then lies in $O\cup L$.
* With $x(A)=9$, ask $O$ and accept exactly when one entry is two.
* Otherwise reject.

Here $x(A)=\sum_{i\in A}x_i$. This costs at most $q+3$, since $q\ge2$.

For the matching lower bound use the last line of the table. Answer 3 at $g$, answer zero on $A\cup L$, and in each of $B,O$ reserve the positive value for its last queried member. Every partial transcript extends to such a passing input by putting each outstanding positive at an unqueried member of its group. By the required-query observation a correct tree must ask $g$ and exhaust both groups. This costs $1+2+q$.

## Two-batch cost

Asking the first $q+5$ columns suffices by the sequential strategy. Suppose a two-batch strategy costs at most $q+4$. Let $S$ be its first list, ignoring repetitions. For any first replies write $Q$ for the set of all columns it asks over both lists on that branch. The same $Q$ must work for every table giving those first replies.

**If $A\subseteq S$**, use the last line of the table. Allow $i$ to range over $B\setminus S$ when this set is nonempty, and fix any $i\in B$ otherwise. Choose $j$ in the same way from $O$. All these choices give identical first replies. The required-query observation forces $Q$ to contain $g$, every as yet unqueried member of $B$, and every as yet unqueried member of $O$. Together with $S$ this gives at least $q+5$ queries.

**If $A\not\subseteq S$**, first dispose of the possibility $O\cup L\subseteq S$. Any passing input of the first line forces $A$ too, costing at least $q+t+2\ge q+5$.

Otherwise give value 5 on the queried members of $A$ and zero on the rest of $S$. Every $j\in(O\cup L)\setminus S$ can be the third positive column of a passing input with those first replies. For $j\in O$, put 2 there and give one member of $A\setminus S$ value 4 and the other member of $A$ value 5. For $j\in L$, put 1 there and give both members of $A$ value 5.

There is at least one such input, so $A\subseteq Q$. The same observation applied for each $j\in O\setminus S$ gives $O\subseteq Q$. This leaves room for at most two other queries. Choose $\ell\in L\setminus Q$, possible since $t\ge3$. The first line of the table with $j=\ell$ gives the same first replies. If any member of $B\cup\{g\}$ is outside $Q$, transfer the unit at $\ell$ to that member. The new table has three positive columns among the first five and fails. It gives all the same answers. Hence $Q$ must also contain $B\cup\{g\}$, again giving $q+5$ queries.

Both cases contradict the proposed budget. This proves the proposition. Combined with the upper bound in [Two batches for two peaks of rank three](../extensions/RANK_THREE.md), it shows that the maximum loss at rank three is exactly two.
