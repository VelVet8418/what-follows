# Two-batch losses for arbitrary peak lengths

Proof draft for independent checking, 20 December 2026. This is a construction of lower bounds on the worst possible loss. For the simpler equal-rank construction with small capacities see [EQUAL_RANKS.md](EQUAL_RANKS.md).

## Result

Let $2\le h\le k$ and $s=h-1$. Choose an integer $1\le e\le k-1$ satisfying

$$
s+k-e\ \le\ \binom{s+e+1}{s}-1 . \tag{1}
$$

For the strongest bound use the least such $e$. The choice $e=k-1$ is always available. Take any $q\ge k-e$ and $t\ge k$.

**Proposition.** On $m=s+k+q+t$ columns there are positive integer capacities and row totals and a pair of thresholds for which

$$
D=q+s+e,\qquad B_2=F=P=q+s+k .
$$

Here an input is a nonnegative integer row $x$ of prescribed total $R$ within column capacities $c$, and $y=c-x$. The table passes when the sums of the largest $h$ entries of $x$ and the largest $k$ entries of $y$ are at least $U,V$ respectively. A query reveals a whole column. The optimal deterministic worst-case costs are $D$ for sequential questions, $B_2$ for a fixed first list and one follow-up list chosen from the replies, $F$ for a fixed list, and $P$ for a sufficient prefix in decreasing capacity order. The rows and their parameters can be exchanged.

The loss $B_2-D=k-e$ holds for every $m\ge s+3k-e$ by fixing $t=k$ and varying $q$.

* If $k\le \binom h2+1$, one can take $e=1$ and obtain a loss of $k-1$.
* If $h=2$, the least $e$ is $\lceil k/2\rceil$, giving a loss of $\lfloor k/2\rfloor$.
* For each fixed $h\ge3$ and growing $k$, the construction gives a loss of $k-O_h(k^{1/(h-1)})$. Indeed $\binom{s+e+1}{s}\ge e^s/s!$, so an $e$ of order $k^{1/s}$ suffices.

## 1. An ordered tree

Use a rooted tree in which every leaf is at distance $s$ from the root and the children of each vertex have a specified order. Give a path from the root to a leaf the cost obtained by adding the child indices along the path, starting indices at one. This counts the questions used if at each node we test its children in order up to and including the child on the path.

**Tree lemma.** For integers $s\ge1$ and $e\ge0$, every number of nonroot vertices from $s$ through

$$
N(s,e)=\binom{s+e+1}{s}-1
$$

is attainable by such a tree with all path costs at most $s+e$.

For $s=1$, take between one and $e+1$ children. For $e=0$, a single path suffices. For the inductive step $s\ge2$, $e\ge1$, make the first child the root of a tree for $s-1,e$. If this is the only child of the original root, the possible sizes fill $[s,1+N(s-1,e)]$. Optionally append at the original root the children of a second tree for $s,e-1$ with all their descendants. Paths in this second part cost just one more than before. The attainable sizes with both parts fill

$$
[2s,1+N(s-1,e)+N(s,e-1)]=[2s,N(s,e)] .
$$

There is no gap since $N(s-1,e)\ge N(s-1,1)\ge2s-2$. This proves the lemma by induction on $s+e$.

By (1) choose a tree with $s+k-e$ nonroot vertices. Each nonroot vertex is a column. Call these the high columns and write $H$ for their set. Identify every root-to-leaf path with its set of $s$ nonroot vertices. Let $A_0$ be the path always following the first child. Its cost is $s$. At least one other path exists since $s+k-e>s$. Every vertex of $H$ belongs to a path.

## 2. Capacities selecting the paths

We assign a capacity to each vertex of $H$. All capacities will exceed three. The sum on $A_0$ will be $S-1$, the sum on every other path $S$, and these will be the only $s$-element subsets of $H$ with capacity sum in $[S-2,S]$.

Put $b=s+3$. Number the nonroot internal vertices arbitrarily from $1$ to $d$. Give vertex number $i$ potential $p_v=b^i$ and give the root and every leaf potential zero. Put

$$
M=b^d,\qquad K=(s+2)(M+3),\qquad S=sK+1.
$$

For a nonroot vertex $v$ with parent $u$, define

$$
c_v=K+p_v-p_u+\eta_v,\qquad
\eta_v=
\begin{cases}
1 & \text{if $v$ is a leaf outside $A_0$,}\\
0 & \text{otherwise.}
\end{cases}
$$

The path sums follow by telescoping. For any $s$-element set $J\subseteq H$ the difference $c(J)-sK$ is a sum of between zero and $s$ unit contributions together with a linear combination of the nonzero potentials. The coefficient at $v$ is

$$
\mathbf 1_{v\in J}-\#\{w\in J:w\text{ is a child of }v\} .
$$

Its absolute value is at most $s$. If any coefficient is nonzero, take the smallest index $i$ with that property. After dividing the linear combination by $b^i$ one obtains an integer nonzero modulo $b$. Thus the absolute value of the combination is at least $b=s+3$. The capacity sum cannot be within one of $sK$.

If all coefficients are zero, each chosen internal vertex has exactly one chosen child and each unchosen nonroot internal vertex has none. The chosen vertices therefore form a union of paths from the root to leaves. Since there are $s$ chosen vertices, they form just one path. This proves the asserted selection property.

## 3. All passing inputs

Add three more groups of columns.

| Group | Number | Capacity |
|---|---|---|
| $Z$ | $e$ | $3$ |
| $O$ | $q$ | $2$ |
| $L$ | $t$ | $1$ |

Put $C=H\cup Z$ and $c(I)=\sum_{i\in I}c_i$, with a similar convention for $x(I)$. Set

$$
R=U=S+1,\qquad V=c(C)-S.
$$

The $s+k=h+k-1$ largest capacities are those in $C$. Their sum is $U+V-1$. Since the first threshold equals the total, a passing row $x$ has exactly $h=s+1$ positive entries and a second-row witness of size $k$ disjoint from its support $X$. Otherwise $U+V$ would be at most $c(C)$.

There are exactly $s$ high columns in $X$. A support with fewer has capacity sum at most

$$
(s-1)(K+M+1)+6<sK+2=U .
$$

With all $s+1$ columns high its sum of capacities is at least $(s+1)(K-M)>sK+3=S+2$. Then the largest possible capacity of a disjoint $k$-set is $c(C)-c(X)+2<V$, since $C\setminus X$ has $k-1$ members. Both strict inequalities follow from the choice of $K$.

Write $J=X\cap H$ and let $j$ be the remaining member of $X$. If $j\in O\cup L$, the largest complementary $k$-set is $C\setminus J$. The two capacity conditions give $S+1-c_j\le c(J)\le S$. If $j\in Z$, the largest complementary $k$-set adds a capacity-two column to $C\setminus X$, giving $S-2\le c(J)\le S-1$. Thus $J$ is a path in all cases.

The passing inputs are exactly those below, with all unmentioned entries zero. A full path uses the capacities on all its vertices. A path one short uses the capacities except for a one-unit deficit at any one vertex.

| Path | Values on the path | Remaining entry |
|---|---|---|
| $A_0$ | Full | $2$ at any $j\in O\cup Z$ |
| $A_0$ | One short | $3$ at any $j\in Z$ |
| Any $A\ne A_0$ | Full | $1$ at any $j\in O\cup L$ |
| Any $A\ne A_0$ | One short | $2$ at any $j\in O$ |

Indeed these are precisely the fillings of total $S+1$ allowed by the path sums and the capacity conditions just derived. Every indicated complementary set witnesses success in $y$.

## 4. Sequential cost

Test the children at each vertex in order until the first positive answer, then continue from that child. If no child is positive, reject. On every passing input these queries find its unique path. They use at most $s+e$ questions, and exactly $s$ if the path is $A_0$.

* For $A_0$, ask $O\cup Z$ and check the first two lines of the table.
* For any other path $A$ with $x(A)=S-1$, ask $O$ and accept exactly when one entry equals two.
* For any other path $A$ with $x(A)=S$, ask every still hidden member of $C$. Accept exactly when $x(C\setminus A)=0$. The residual unit then lies in $O\cup L$.
* Reject in all remaining cases.

Any acceptance of the first two kinds accounts for the full first-row total on the specified positions. In the third case the total ensures the last unit occupies exactly one position. Hence the strategy is correct also on inputs outside the passing list. Its three possible cost bounds are $s+q+e$, $s+e+q$ and $s+k$, all at most $q+s+e$ by $q\ge k-e$.

At cost at most $q+s+k-1$, at least $t+1\ge h+1$ columns remain hidden. On any passing input, a positive entry of value at least two must then have been queried before a correct decision can be made. Otherwise a hidden zero can receive one unit from that entry, creating $h+1$ positive entries and causing failure with unchanged answers.

For the sequential lower bound use the first line of the table. Fill $A_0$, reserve the two units for the last queried member of $O\cup Z$, and answer zero elsewhere. At any earlier stop, put the two units in an unqueried position of this group. The observation forces all of $A_0$ and all of $O\cup Z$ to be asked, costing $s+q+e$.

## 5. Two-batch cost

Asking $C\cup O$ suffices by the sequential plan. Suppose two batches cost at most $q+s+k-1$. Let $I$ be the first list and $Q$ the union of both lists on any particular first reply. The same $Q$ applies to all inputs giving that first reply.

**First suppose some path $A\ne A_0$ is not contained in $I$.** If $O\cup L\subseteq I$, the third line of the table forces $A$ as well, costing at least $q+t+s\ge q+k+s$.

Otherwise give the full capacities on $I\cap A$ and zeros on the rest of $I$. Every $j\in(O\cup L)\setminus I$ permits a passing input with these first replies. For $j\in O$, reduce one member of $A\setminus I$ by one and put two at $j$. For $j\in L$, fill $A$ and put one at $j$. All path entries in these assignments are at least two. At least one such input exists, forcing $A\subseteq Q$. Using each $j\in O\setminus I$ in turn forces $O\subseteq Q$.

The budget now allows at most $k-1$ other positions. Choose $\ell\in L\setminus Q$ and use the third line of the table with its unit at $\ell$. If any member of $C\setminus A$ is outside $Q$, move the unit there. The new row fails since a full path $A\ne A_0$ allows that unit only in $O\cup L$. The answers agree. Hence every member of $C\setminus A$ must be asked, contradicting the budget.

**Now suppose every path $A\ne A_0$ is contained in $I$.** Use the first line of the table. Vary $j$ through $(O\cup Z)\setminus I$, or fix any $j\in O\cup Z$ if this difference is empty. These inputs agree on $I$ and force $Q$ to include $A_0$ and all of $O\cup Z$. Every high vertex lies on a path, so together with $I$ this includes $H\cup O\cup Z$. The cost is again at least $q+s+k$.

This proves $B_2=F=P=q+s+k$, completing the proof.

## 6. Small numerical realizations

The potential construction supplies explicit integers for all parameters, but smaller capacities suffice in particular cases. The proof needs the path sums and their isolation in $[S-2,S]$, the high columns all above three, and the two capacity exclusions in Section 3.

For $(h,k)=(3,4)$ take $e=1,q=3,t=4$. Use five high capacities $17,14,13,9,6$. The first root child has capacity 9 and has children of capacities 13 and 14 in that order. The other root child has capacity 17 and its only child has capacity 6. The primary path sums to 22 and the other two to $S=23$. These are all the pairs with sums from 21 through 23. Every triple of high columns has sum above 25, and one high column with two low columns has sum below 24. Thus

$$
c=(17,14,13,9,6,3,2,2,2,1,1,1,1),\qquad
R=U=24,\quad V=39
$$

gives $D=6$ and $B_2=F=P=9$.

For $h=2$ and any $k\ge2$, use $e=\lceil k/2\rceil$, one high column of capacity 6 first in the tree, and $k-e$ high columns of capacity 7. All are children of the root. Take the three lower groups as above. Here $S=7$, $U=R=8$, and $V=7k-4e-1$. The same proof gives $D=q+1+e$ and $B_2=q+1+k$.
