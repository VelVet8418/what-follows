# The full fixed-list saving at $m\ge h+k+1$

Working proof for independent review, 20 December 2026. This construction uses the information model of the What Follows? project. It gives a sufficient size and makes no claim of minimality or priority.

## Statement

Fix two ranks $h,k\ge2$. Write $a=\min(h,k)$ and $p=\max(h,k)$. For **every $m\ge a+p+1$** there are positive integer column totals, positive row totals and integer thresholds giving

$$
C_{\max}=D=B_2=a,\qquad F=P=a+p .
$$

Here the two rows are complementary integer allocations within their column capacities, with the row totals fixed. The decision requires the sum of the largest $h$ entries in the first row and the largest $k$ in the second to meet their respective thresholds. $C_{\max}$ is the largest minimum certificate size over all feasible tables. A certificate consists of disclosed columns whose values force that table's decision. $D,B_2,F$ are the minimum deterministic worst-case costs of sequential queries, two batches and a fixed list. $P$ is the shortest sufficient prefix length in decreasing capacity order, ties arbitrary.

The project bound $F-D\le p$ therefore has equality for every size in this range. The proof of all five costs below is independent of that bound. In particular this family has no loss from using two batches.

## Construction

Name the row of smaller rank first. A row of equal rank can be chosen either way. Use the following integers.

$$
M=4,\qquad H=p+3,\qquad N=2H-1=2p+5,\qquad s=m-a-p\ge1 .
$$

| Columns | Number | Capacities |
|---|---:|---|
| $A$ | $a-1$ | $N$ each |
| $W$ | $p$ | The distinct integers $H,H-1,\ldots,M$ |
| $B$ | 1 | 2 |
| $L$ | $s$ | 1 each |

Write $c(I)$ for the sum of capacities on $I$. The first row $x$ has total $R=(a-1)N+1$. Every integer row with this sum and $0\le x_i\le c_i$ is possible, and $y=c-x$. For $T_j$ the sum of the $j$ largest entries, require

$$
T_a(x)\ge U=R,\qquad T_p(y)\ge V=c(W)-1 .
$$

The equivalent strict caps are $u=R-1$ and $v=c(W)-2$. Both row totals are positive. For the opposite rank order exchange the rows and thresholds and use first-row total $\sum_i c_i-R$.

One may also take any integer $M\ge4$ and use $H=M+p-1$, $N=2H-1$. The same argument applies.

## Which tables pass?

Every first row has at least $a$ positive entries because $(a-1)N<R$. Its test is exactly that it have at most $a$ positive entries. A passing row must use **all** of $A$. Otherwise its largest $a$ entries sum to at most

$$
(a-2)N+H+(H-1)=(a-1)N<R ,
$$

by the two largest capacities outside $A$. Thus there is exactly one positive entry outside $A$. Put

$$
d_i=N-x_i\quad(i\in A),\qquad T=R-x(A)=1+\sum_{i\in A} d_i .
$$

The following table gives the full decision after all of $A$ is known. A zero in $A$ gives immediate failure.

| Remaining first-row total | Condition for success, assuming all of $A$ positive |
|---|---|
| $T=1$ | Every completion passes |
| $T=2$ | $x_B=2$ |
| $T\in\{M,\ldots,H\}$ | Some $d_i=T-1$ and the unique column $w\in W$ of capacity $T$ has $x_w=T$ |
| All other $T$ | No completion passes |

Indeed for $T=1$ the residual unit already occupies a single position. Row $y$ loses at most one unit on $W$. For $T\ge2$ a passing row cannot use a unit column as its sole other positive entry. Using $B$ requires $T=2$ and then leaves $W$ intact.

It remains to check a single occupied $w\in W$ with $x_w=T\ge2$ and capacity $b=c_w\ge T$. The sum of $y$ on $W$ is $c(W)-T<V$. For any other set $Y$ of $p$ positions put $j=|Y\setminus W|=|W\setminus Y|\ge1$. The total on its outside positions satisfies

$$
y(Y\setminus W)\le (T-1)+(j+1)=T+j.
$$

Indeed the entire contribution available on $A$ is $T-1$. Among the at most $j$ other outside positions, at most one has capacity two and the rest have capacity one.

* If $w\in Y$, then $y(Y)\le c(W)-T-4j+T+j=c(W)-3j<V$.
* If $w\notin Y$ and $j\ge2$, then $y(Y)\le c(W)-b-4(j-1)+T+j\le c(W)+4-3j<V$.
* For $w\notin Y$ and $j=1$, the witness works exactly when the one replacement contributes at least $b-1$. Since $b-1\ge3$, this must be a deficit.

Thus the second row passes exactly when some $d_i\ge b-1$. But $d_i\le T-1\le b-1$, so this is equivalent to $T=b$ and $d_i=T-1$ at one position. This proves the table.

As a check there are exactly $a(p+1)+s$ passing tables. The residual unit has $p+1+s$ possible positions, and each of the $p+1$ larger permitted totals allows $a-1$ choices for the position carrying the deficit.

## Adaptive and certificate costs

Ask $A$ in the first batch. The table gives at most one additional query. Hence $D\le B_2\le a$.

On any row, disclose any $a$ positive entries. If their sum is less than $R$ then there are more than $a$ positive entries and the first row fails. If their sum is $R$ the remaining entries are zero and the entire table is determined. This gives $C_{\max}\le a$.

Take a passing row with $x_B=2$, one member of $A$ at $N-1$, all other members of $A$ at $N$, and zero elsewhere. It has $a$ positive entries, each at least two, and $p+s\ge a+1$ empty positions. Fewer than $a$ observations leave both an unobserved positive position and an unobserved empty one. Moving a unit from the former to the latter produces a feasible row with $a+1$ positive entries and opposite decision. This table needs $a$ observations. Every path to a correct leaf is a certificate, so

$$
a\le C_{\max}\le D\le B_2\le a .
$$

## Fixed lists and prefixes

Knowing $A\cup W\cup\{B\}$ suffices by the decision table. This is exactly the first $a+p$ columns, regardless of ties. To prove necessity in cardinality, we give a decision-changing unit transfer for each pair of distinct positions with at least one outside $L$. Write $C=W\cup\{B\}$.

For each $w\in C$ there is a passing table with $x_w=c_w$, all other entries outside $A$ zero, and a single deficit $c_w-1$ in $A$ at any chosen member. All positive entries are at least two, since $N-(H-1)=H$.

* For a pair consisting of $w\in C$ and another position outside $A$, use that table. Move a unit from $w$ to the other position. Now there are $a+1$ positive entries.
* For a pair consisting of a member of $A$ and any position outside $A$, choose $w\in C$ different from the outside position. Move a unit from the given member of $A$ to that empty position. Again there are $a+1$ positive entries.
* For two distinct members of $A$, take $w\in W$ and put its entire deficit $c_w-1$ at the first member. Transfer a unit from the second member to the first. The resulting deficits $c_w-2$ and $1$ are both positive, so no deficit equals $c_w-1$. The row fails by the decision table.

No sufficient fixed list can omit both endpoints of any such pair. It can leave at most $s$ positions unqueried, since it must leave either only positions in $L$ or at most one position altogether. Therefore $F\ge m-s=a+p$, proving $F=P=a+p$.

## Small instances

| Ranks | Capacities | $R$ | Strict caps $(u,v)$ | $C_{\max},D,B_2$ | $F,P$ |
|---|---|---:|---|---:|---:|
| $2,2$ | $9,5,4,2,1$ | 10 | $(9,7)$ | 2 | 4 |
| $2,3$ | $11,6,5,4,2,1$ | 12 | $(11,13)$ | 2 | 5 |
| $3,3$ | $11,11,6,5,4,2,1$ | 23 | $(22,13)$ | 3 | 6 |
