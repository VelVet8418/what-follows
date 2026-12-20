# How much can the next answer save?

Saarland's three-month proof and eleven-month worst case address different questions. To measure the value of choosing the next question from earlier answers, compare **two worst cases**. For two groups and the two largest months, the difference is at most **two questions**. Examples attain two with arbitrarily many periods.

## Model and result

There are $m$ months with known positive integer totals $c_\ell$. Delete zero-total months first. An unknown first row $x$ satisfies $0\le x_\ell\le c_\ell$, $x_\ell\in\mathbb Z$ and $\sum x_\ell=R$. The other row is $y=c-x$. Its total $S=\sum c_\ell-R$ is public too. Assume $R,S>0$. Every such table is possible. One question discloses one whole column, or equivalently $x_\ell$. Fix $2\le h<m$ and integer caps $u,v$. With $T_h$ the sum of the largest $h$ coordinates, the decision is

$$
f(x)=[T_h(x)>u]\ \land\ [T_h(y)>v].
$$

The two sets of months can differ. For a comparison with baseline shares, multiply each share by its current row total and round down to get its cap. The proof needs only the two caps. If deleting zero columns leaves at most $h$ columns, both peak sums equal the respective annual totals and no question is needed.

* $F$ is the minimum number of questions on a **fixed list**, chosen before any answers, sufficient on every table.
* $D$ is the minimum **worst-case depth** of a deterministic decision tree. The next question may depend on all earlier answers.
* $C(x)$ is the size of a shortest certificate for a **particular table**. It is a set of columns whose actual values force the same decision on every completion.

We always have $\max_x C(x)\le D\le F\le m-1$. The questions on a path to a leaf certify the decision. A fixed list is a permissible tree, and the last column follows from the totals.

**Theorem.** For every instance in this model,

$$
F-D\le 2h-2.
$$

When $h=2$, the best universal bound is exactly $2$. The proof and the family attaining equality are below. No claim of priority is made.

## A fixed-list calculation

Connect two different months if there are opposite decisions on two tables differing only by a transfer of one unit between those months in row $x$, with the reverse transfer in row $y$. A fixed list works precisely when it meets every edge.

Indeed, any missed edge gives opposite decisions with identical observations. Conversely, two tables agreeing on the list are connected by transfers among the unobserved columns. Move one unit from a coordinate above its target to one below. This stays in the box and decreases the distance to the target. Different decisions along this path would give a missed edge.

In fact, being equal or **not connected by an edge** is an equivalence relation. Suppose $i,j$ have no edge, and neither do $j,k$, with the three indices distinct. Route any feasible transfer from $i$ to $k$ through $j$. If $x_j<c_j$, move $i\to j$ first. Otherwise $x_j=c_j>0$ and we can move $j\to k$ first. Neither step changes the decision, proving transitivity. Consequently

$$
F=m-\max\{ |L|:L\text{ is an equivalence class}\}.
$$

This calculation works for any decision on the same bounded integer rows. The next bound uses the specific peak decision.

## Proof of the theorem

Sort months by nonincreasing $c_\ell$, breaking ties arbitrarily. Let $P$ be the shortest **prefix** that suffices as a fixed list. We use $F\le P$ and do not require equality. If $D\le1$ then $F=D$, since a tree of depth one can only ask a fixed first question. With $D\ge2$ the conclusion follows immediately if $P\le2h$. Hence assume $P\ge2h+1$. We will force at least $P-2h+2$ questions.

### One transfer between opposite decisions

The prefix $E=\{1,\ldots,P-1\}$ misses an edge by the fixed-list calculation. Take an endpoint table with decision zero and one with decision one. Call a row failing its cap test at the zero endpoint $x$, interchanging the names of the two rows and their caps if necessary. Write $z$ for that row at the zero endpoint and $w$ at the one endpoint. Then

$$
w=z+e_i-e_j,\qquad i,j\notin E,\qquad T_h(z)\le u<T_h(w).
$$

Here $e_i$ is the unit vector at $i$. Every set witnessing $T_h(w)>u$ must include $i$ and exclude $j$. Choose one and denote its other $h-1$ indices by $A$. Write

$$
t=z_i,\qquad d=z_j,\qquad s=\min_{\ell\in A\cup\{i\}} z_\ell .
$$

We have $t+\sum_{a\in A}z_a=u$, since the same sum increased by exactly one. Every entry of $z$ outside $A\cup\{i\}$ is at most $s$, since it could otherwise replace a smallest entry and violate the cap at $z$. In particular $1\le d\le s\le t$. Each column in $E$ has capacity at least $\max(c_i,c_j)$, and $c_i\ge t+1$.

In the following reply rules, repeated questions get the same reply. Columns outside the indicated set of variable columns always receive their value in $z$. To force $k$ questions it suffices to keep two opposite completions through the first $k-1$ distinct questions. A shorter transcript can be extended by asking further distinct columns.

### Case 1. Both rows fail at the zero endpoint

In this case choose the naming of the rows so that $c_i\le c_j$. Exchanging rows exchanges the recipient and donor, so this is possible. A witness for the other row at the one endpoint uses $j$ and omits $i$. Write $H$ for its other $h-1$ indices.

Use the variable columns

$$
B=(E\setminus(A\cup H))\cup\{i,j\},\qquad |B|\ge P-2h+3 .
$$

Answer the first $|B|-2$ distinct questions in $B$ with the multiset of $z$ values on $B\setminus\{i,j\}$, in any fixed order. All are at most $s$. Of the two remaining places, assign one to play the part of $i$ and one the part of $j$, with capacities at least $c_i$ and $c_j$ respectively. Only the original $i$ can have capacity below $c_j$, so this is always possible.

Complete the two places by $(t,d)$ or $(t+1,d-1)$. Both conserve the total and fit the capacities. The first is a permutation of $z$, so the first row fails. In the second, the first row passes on $A$ together with the new recipient. The second passes on $H$ together with the new donor, whose second-row value is at least $c_j-(d-1)$. This forces $|B|-1\ge P-2h+2$ questions.

### Case 2. The other row already passes at the zero endpoint

Choose a witness $Y$ of $h$ columns for $T_h(c-z)>v$ that omits $i$. If the witness uses $i$, replace it by any $\ell\in E\setminus(A\cup Y)$. Such a column exists since $|E|\ge2h$. We have $c_\ell\ge c_i$ and $z_\ell\le s\le t$, so the replacement does not reduce the sum.

Put

$$
B=(E\setminus(A\cup Y))\cup\{i\},\qquad b=|B|\ge P-2h+1\ge2 .
$$

We first force $b$ questions using the variable columns $B\cup\{j\}$. Let $L$ be the list of values of $z$ on $B\setminus\{i\}$ in an order with a positive value last if one exists. Reply to successive distinct questions in $B$ with successive members of $L$. If asked about $j$, reply $d$ if $L$ has a positive member and $d-1$ otherwise.

After $b-1$ distinct questions in these variable columns, two places remain.

* If $j$ is unasked, the other place and $j$ can receive $(t,d)$ or $(t+1,d-1)$.
* If $j$ was asked and the last value of $L$ is $a>0$, the two remaining places in $B$ can receive $(t,a)$ or $(t+1,a-1)$.
* If $j$ was asked and $L$ consists of zeros, the two remaining places can receive $(t,1)$ or $(t+1,0)$. The reply $d-1$ at $j$ accounts for the extra unit.

All pairs conserve the total and fit the capacities. The first option always fails in row $x$. Its $h$ entries on $A$ and the place receiving $t$ sum to $u$, and all others are at most $s$. The second option passes there with $t+1$. It also passes in row $y$, since $Y$ is disjoint from $B$ and the first-row value at $j$ never exceeds $d$. Thus $D\ge b$.

Only $b=P-2h+1$ still needs an extra question. In that event $A$ and $Y$ are disjoint subsets of $E$. We give two ways to force that question, covering all possibilities.

**A companion fits in every candidate column.** Suppose some $a\in A$ satisfies $z_a\le t+1$. Add $a$ to $B$. Answer the first distinct question in $B\cup\{a\}$ by $z_a$, treating that place as the fixed companion in place of $a$. Every column in this enlarged set has capacity at least $t+1$. On the remaining $b$ places and $j$ use the previous rule with the same list $L$. The reply for $j$ works even if asked first. After $b$ distinct questions in $B\cup\{a,j\}$, one was spent fixing the companion and the previous ambiguity still holds. The sum on the companion set is unchanged, and $Y$ was untouched apart from the possible improvement at $j$.

**Every companion is large.** Otherwise $z_a\ge t+2$ for every $a\in A$. Follow the previous rule through $b-1$ distinct questions in $B\cup\{j\}$. If a total of $b$ questions includes one outside this set, the previous ambiguity suffices. If all $b$ are inside, reply to the last one from the passing completion constructed above. An opposite completion now follows by moving one unit of row $x$ from any $a\in A$ to any $\ell\in Y$. Both columns are unasked. There is room, since $z_\ell\le t$ and $c_\ell\ge t+1$. Every companion in $A$ is still at least $t+1$, and every entry outside $A$ is at most $t+1$. So the largest $h$ entries sum to at most $\sum_{a\in A}z_a-1+(t+1)=u$. The decision flips.

Both subcases force $b+1=P-2h+2$ questions. This finishes the proof.

## A family attaining the bound for two months

Let $q\ge2$ be an integer. The monthly totals and parameters are

$$
c=(4,3,3,\underbrace{2,\ldots,2}_{q},1,1),\quad R=6,\quad S=2q+6,\quad u=v=5 .
$$

There are $q+5$ months. Call the first month $A$, the next two $B,C$, and the $q$ months with total two the candidates. Row $x$ must put all six units into at most two months to pass. Directly checking its possible pairs leaves exactly these passing rows.

* **Type I** has $x_B=x_C=3$ and zeros elsewhere. In $y$ the four and a two sum to six.
* **Type II** has $x_A=4$ and two in one candidate, with zeros elsewhere. In $y$ the two threes sum to six.

The other possible support is $A$ with $B$ or $C$. The allocations there are $(3,3)$ and $(4,2)$. Either leaves at most $3+2$ for the peak of $y$, so the decision is zero.

**Fixed lists.** The pair $\{B,C\}$ is an equivalence class, as is the pair of unit months. Every passing row has both threes full or both empty, and both unit months empty, so neither pair has an internal edge. For any other pair a passing row has one of the two full and the other empty. Transfer one unit from the full month to the empty one. The result has three positive entries in $x$ and fails. Thus $F=q+3$.

**Adaptive questions.** Ask $A$. A reply of zero requires checking $B,C$ for Type I. A reply of four requires checking the $q$ candidates for a two. Every other reply decides zero. This takes at most $q+1$ questions, so the theorem gives equality. There is also a direct lower bound. Reply four at $A$ and zero everywhere else for up to $q$ questions. If a candidate is still hidden, a Type II completion is possible, as is a failing completion splitting the remaining two units into two different hidden months other than $A$. If all $q$ candidates were asked, Type I is possible and one unit moved from $B$ to a unit month gives a failure.

**Certificates.** Each passing row is certified by its two positive entries. No one question certifies it, since an unobserved positive entry can lose one unit to a different unobserved empty month. A failing row with an entry outside the allowed passing values at that position is certified by that one entry. Otherwise the threes are each zero or three, the four is zero or four, the candidates are zero or two and the unit months zero. The total six then permits only the two passing types or three candidates each carrying two. In the latter case observing two of those candidates certifies failure. Thus $\max_x C(x)=2$ while $D=q+1$.

**A falling aggregate peak.** The caps can come from the following baseline with the same row totals, in the same order of months,

$$
x^0=(3,2,1,\underbrace{0,\ldots,0}_{q},0,0),\qquad
y^0=(3,2,1,\underbrace{2,\ldots,2}_{q},0,0).
$$

The aggregate peak falls from ten to seven. The two baseline peak sums are both five. All choices of current table in the model share that aggregate decline. These examples are synthetic, with zero cells permitted.
