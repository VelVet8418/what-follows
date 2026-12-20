# The minimum number of columns for the full fixed-list saving

Working proof for review, 20 December 2026. The new upper bound at small sizes is proved below and in [the support lemma](SUPPORT_CASE.md). The argument uses the boundary-transfer setup of the project's general rank bound. The main theorem now has a [Lean formalization](formal/FORMAL.md).

## Result

Columns have positive integral capacities $c_b$. Every integral row $0\le x\le c$ of the given total $R$ is feasible, and $y=c-x$. The decision requires both $T_h(x)\ge U$ and $T_k(y)\ge V$, where $T_j$ is the sum of the largest $j$ entries. The thresholds are integers. Throughout $2\le h,k<m$. Put $a=\min(h,k)$ and $p=\max(h,k)$. Write $D,F,P$ for the optimal deterministic depth, the optimal fixed-list length and the least sufficient prefix length in any fixed nonincreasing capacity order.

**Theorem.** If $m\le h+k$, then

$$
F\le D+p-1 .
$$

Consequently the minimum size for $F-D=p$ is exactly $h+k+1$. The matching construction in [SMALL_SHARPNESS.md](../extensions/SMALL_SHARPNESS.md) works at every size from that point on. The theorem here concerns $F$. The final section shows that $P=D+p$ is possible even when $D<a$ and $m=h+k$.

The proof only needs to exclude $F=P=D+p$ by the project bound $D\le F\le P\le D+p$. In fact we exclude this equality directly. The simultaneous-failure argument below also proves a strict improvement for $P$ whenever the transfer at its boundary can be chosen with both rows failing on the same side.

## Setup and reply convention

Suppose $m\le a+p$ and $F=P=D+p$. Set

$$
d=D=P-p,\qquad r=m-P .
$$

The last entry is determined by the sum, so $r\ge1$ and $d+r\le a$. In particular $d<p$. Also $d\ge2$, because a tree of depth zero or one is a fixed list.

Index the capacities in the chosen order, and put $E=[P-1]$. There are two feasible tables with opposite decisions differing by a unit transfer between $P$ and $P+1$. To see this, join two positions if some feasible unit transfer between them changes the decision. A list suffices exactly when it meets every edge. Indeed completions agreeing on the list can be connected by unit transfers on unobserved positions, repeatedly moving a surplus to a deficit. Nonadjacency, with equality included, is transitive. To route a move from $b$ to $e$ through $f$, first move from $b$ to $f$ if $f$ has room, otherwise first move from $f$ to $e$. Positive capacity ensures the latter is possible. Thus the positions strictly after $P$ are in one nonadjacency class and $P$ is outside it by minimality.

Call a failing row $x$, exchanging rows, thresholds and ranks together if necessary. Write the tables as

$$
x^+=x+e_i-e_j,\qquad y^+=y-e_i+e_j,\qquad \{i,j\}=\{P,P+1\},
$$

where the plus table passes. Every column of $E$ has capacity at least $\max(c_i,c_j)$, and those after both endpoints have capacity at most $\min(c_i,c_j)$. Put $u=U-1$, $v=V-1$. There is a maximizing set $X=A\cup\{i\}$ of size $h$ omitting $j$, with

$$
x(X)=u,\qquad t=x_i,\qquad q=x_j,\qquad s=\min_{b\in X}x_b,\qquad
1\le q\le s\le t<c_i .
$$

Indeed any passing witness in $x^+$ must use $i$, omit $j$ and have gained exactly one unit. Every position outside $X$ has value at most $s$ in $x$.

We rule out a tree of depth $d$ by answering any $d$ distinct queries while leaving opposite completions. Repeats give no information. Shorter histories extend to length $d$. In a group of positions, serving a list means giving its entries to successive distinct queries there, without knowing future questions. A commitment fixes one completion in that group before giving the answer that ends the ambiguity there. All unmentioned positions keep their original values. Replies specified in the second row are converted by subtraction from the capacity.

## 1. Both rows fail

In this case the same reasoning gives $Y=H\cup\{j\}$ omitting $i$, with

$$
y(Y)=v,\quad t'=y_j,\quad q'=y_i,\quad
s'=\min_{b\in Y}y_b,\quad 1\le q'\le s'\le t'<c_j .
$$

Every entry of $y$ outside $Y$ is at most $s'$. Now $c_i=t+q'$ and $c_j=t'+q$. Define

$$
G=E\setminus(A\cup H),\quad
I=E\cap(A\setminus H),\quad
W=E\cap(H\setminus A),\quad
g=|G|,\quad \lambda=d-g .
$$

Since $|E|=p+d-1$ and each companion set has size at most $p-1$, we have $|I|,|W|\ge\lambda$.

**The basic group.** For this rule choose the row names so that $c_i\le c_j$. We can choose the names afresh before any replies in the other cases below. In $B=G\cup\{i,j\}$ serve the $g$ original $x$-values from $G$. These fit since they are at most $s\le t<c_i$. The two remaining positions can be assigned roles $i',j'$ with capacities at least $c_i,c_j$, respectively. Indeed only one position could be smaller than the larger of these bounds. Complete the two positions with

$$
(t,q)\qquad\text{or}\qquad(t+1,q-1).
$$

The first permutes the first row and fails. The second passes on $A\cup\{i'\}$ and $H\cup\{j'\}$. This forces $g+1$ questions, enough if $\lambda\le0$. Assume $\lambda\ge1$.

**Sufficient mass on each side.** If $y(I)\ge\lambda$ and $x(W)\ge\lambda$, redistribute these two totals within the respective intervals

$$
0\le y_b\le\min(s',c_b-s)\quad (b\in I),\qquad
0\le x_b\le\min(s,c_b-s')\quad (b\in W).
$$

Every upper bound is at least one. The old entries satisfy the bounds, so each redistribution can give positive values to at least $\lambda$ places. Both witness sums are preserved. Use the basic group, committing to its failing completion upon the $(g+1)$st query there. When that many queries in $B$ have been made, at most $\lambda-1$ queries were outside. Some unasked $b\in I$ with $y_b>0$ and $w\in W$ with $x_w>0$ remain. The first witness sum is $u$ and the second is at least $v$. Moving one unit of $x$ from $w$ to $b$ raises both sums by one.

**Little mass on one side.** Otherwise choose the row names so that $n=y(I)<\lambda$. Give one in row $y$ to the first $n$ queries in $I$ and zero to the rest. Complete it in the same manner in any order of the free positions. This preserves the requisite sums and bounds. As long as $I$ has any free position one can leave a zero there, even when $s'=1$. Put $W_0=\{w\in W\mid y_w=s'\}$ and $l=|W_0|$.

If $c_i\ge s'$, use the group $B\cup W_0$. In row $y$ serve $l$ copies of $s'$, then the old values on $G$. The remaining two places can take roles $i',j'$ as before, with

$$
(q',t')\qquad\text{or}\qquad(q'-1,t'+1).
$$

The first choice permutes the second row and fails its test. The second passes both tests using the reassigned companions in row $y$ and the position $i'$ in row $x$. This forces $g+l+1$ questions. Commit to the passing choice at that query. If it has been reached, at most $\lambda-l-1$ questions were outside this group. Thus an unasked $w\in W\setminus W_0$ and a free zero in $I$ remain. Move one unit of $y$ from $w$ to that zero. The second peak falls to $v$, because every inside entry remains at least $s'$ and every outside entry is at most $s'$.

Suppose next that $c_i<s'$ and $G$ is empty. Use the passing completion with the indicated distribution on $I$. All entries outside $Y$ are at most $s'-1$ in row $y$. Within $E$ such positions are in $I$, and elsewhere they have capacity at most $c_i$. Both $W\cup\{j\}$ and $I\cup\{i\}$ have at least $d+1$ positions. Move one unit of $y$ from a hidden member of the first set to a hidden member of the second. The donor remains at least $s'-1$. The recipient reaches at most $s'-1$, since $s'>c_i\ge2$ and $y_i^+=q'-1\le c_i-1$. The second peak falls to $v$.

Finally suppose $c_i<s'$ and $G$ is nonempty. Choose $f\in G$ and put $e=c_f-c_j\ge0$. Since $y_f\le s'\le t'$, we have $q+e\le x_f\le s$. Rotate three entries of the failing table as follows.

$$
\widetilde x_i=x_f-e,\qquad \widetilde x_j=t,\qquad \widetilde x_f=q+e .
$$

The total is unchanged. The first witness becomes $A\cup\{j\}$ and the second $H\cup\{f\}$, still with sums $u,v$. Indeed $\widetilde y_f=t'$, $\widetilde y_i\le c_i-1<s'$ since $\widetilde x_i\ge q\ge1$, and

$$
1\le c_j-t\le c_f-x_f\le s'.
$$

Keep $i$ fixed at its new value. In $G\cup\{j\}\cup W_0$ serve $l$ copies of $s'$ in the second row and the old $y$-values on $G\setminus\{f\}$. The last two places, both of capacity at least $c_j$, take

$$
(c_j-t,t')\qquad\text{or}\qquad(c_j-t-1,t'+1).
$$

The first permutes the modified second row. The second passes both tests, since the first of these positions gives at least $t+1$ in row $x$. This forces $g+l$ queries. At that query commit to the passing choice, giving $c_j-t-1$ to the just-queried position and reserving $t'+1$ for the single free position.

There are at most $\lambda-l$ further queries or earlier queries outside this group. The reserved high position together with $W\setminus W_0$ supplies at least $\lambda-l+1$ donors. The positions in $I\cup\{i\}$ supply at least $\lambda+1$ potential recipients, with a free zero available if any of $I$ are free. A hidden donor can send one unit of $y$ to a hidden recipient below $s'$. The second peak again falls to $v$. This accounts for the query that would otherwise be lost by fixing $i$.

## 2. Only the first row fails

Choose a maximizing $k$-set $Y$ in $y$, omitting $i$ if possible. Write

$$
G=E\setminus(A\cup Y),\quad I=E\cap(A\setminus Y),\quad
W=E\cap(Y\setminus A),\quad
g=|G|,\quad \lambda=d-g,\quad w=|W|.
$$

Now $|I|\ge\lambda-1$ and $w\ge\lambda$. We will use a passing witness $Y^+$ in $y^+$ satisfying

$$
W\subseteq Y^+\subseteq Y\cup\{j\}.
$$

If $i\notin Y$, take $Y^+=Y$. Otherwise $i$ is in every maximizer, so all entries outside $Y$ are strictly below $y_i$. On $E\setminus A$ we have $y_b=c_b-x_b\ge c_i-t=y_i$. Thus $G$ is empty. If $j\in Y$ the sum on $Y$ is unchanged. Otherwise only $j$ need enter a maximizer in the new row. The other outsiders are all at most $y_i-1$ and at most any unchanged member of $Y$. Members of $W$ are at least $y_i$, so they can all be retained.

**A group forcing $g+1$ questions.** Use $T=G\cup\{i,j\}$. For $g=0$ use the original pair. Otherwise $i\notin Y$. On $G\cup\{i\}$ serve the $x$-values of $G$ with a positive value last if there is one. At $j$ give $q$ if the list contains a positive value and $q-1$ otherwise. After $g$ queries in $T$ fill the two remaining positions by

| Status | Failing | Passing |
|---|---|---|
| $j$ hidden, placed second | $(t,q)$ | $(t+1,q-1)$ |
| $j$ queried, last list value $z>0$ | $(t,z)$ | $(t+1,z-1)$ |
| $j$ queried, list all zero | $(t,1)$ | $(t+1,0)$ |

All non-$j$ positions fit $t+1$. The sums agree with the original, and the other first-row values in the group are at most $s$. The passing choice raises the first peak by one and does not decrease the second-row sum on $Y$. This proves the assertion, giving a contradiction if $\lambda\le0$. Henceforth $\lambda\ge1$.

### 2.1. The group $W$ has mass above $s$, or is a singleton at $s$

For $x(W)>s$, redistribute the same total on $W$ within $[0,s]$, leaving values $s,z$ for the last two positions with $1\le z\le s$. This is possible since $s+1\le x(W)\le ws$. In the singleton case the value is already $s$.

The groups $T$ and $W$ force $g+1$ and $w-1$ queries in sum. Until $T$ reaches its count, its opposite choices work with the unaltered total and values bounded by $s$ on $W$. Both second-row witnesses contain $W$. Until $W$ reaches its count, the failing completion of $T$ permits the two choices $(s,z)$ and $(s+1,z-1)$ in $W$. The latter raises the first peak by replacing a smallest entry, and preserves the second-row witness sum. At the first group to reach its count, commit to the failing choice on $T$ or the unaltered choice on $W$ as applicable. Reserve a positive value at the last free position of $W$. A singleton needs no queries for this.

Thus we have forced $g+w\ge d$ queries. Equality requires $w=\lambda$, hence $|E\cap A|=p-1$, $h=p$ and $A\subseteq E$. The only remaining history of length $d$ to check has exactly the indicated counts in the two groups and no other queries.

If some $b\in A$ is below capacity, use the failing completion and move one unit of $x$ from the hidden positive member of $W$ to $b$. The first peak rises and the sum of $y$ on $Y$ does not decrease.

Otherwise all entries of $A$ are full, hence at least $t+1$ and $s=t$. If $W$ reaches its count last, use $(s+1,z-1)$ there with $z-1$ hidden. If $T$ reaches its count last and $j$ is hidden, use its passing choice, leaving $q-1$ at $j$. In either situation moving one unit of $x$ from a member of $A$ to the indicated hidden low position drops the first peak to $u$. If $T$ reaches its count last and the hidden position is different from $j$, give it role $t$ in the failing choice. Move a unit from the hidden positive member of $W$ to that position. The first peak rises and the sum of $y$ on $Y$ does not decrease. All choices depend only on the history at commitment.

### 2.2. The group $W$ has a low position

In the remaining case $x(W)\le s$, and $W$ is not a singleton at $s$. Serve the old values of $W$ with a value below $s$ last. This is possible since at most one position can equal $s$. Capacities on $W$ are at least $t+1$. The two second-row witness sums are unchanged by permutations within $W$.

Set

$$
K=\{b\in I\mid x_b\le t+1\},\qquad l=|K|,\qquad
L=\{b\in A\setminus K\mid x_b\ge s+1\}.
$$

We first show that $l+|L|\ge\lambda$ forces at least $d+1$ questions.

If $g\ge1$, then $i\notin Y$. Enlarge $T$ by $K$. Give the old $K$-values to the first $l$ queries in $G\cup\{i\}\cup K$. Their positions now play the roles of $K$ in the peak. Run the preceding rule on the remaining $g+1$ positions and $j$. The answer at $j$ is independent of its query time. After $g+l$ queries in the enlarged group, at least $l$ non-$j$ positions have been queried, so the two completions still work. This forces $g+l+1$ questions. At that query commit to the passing choice. At most $\lambda-l-1$ questions were outside the group. An unasked member of $L$ can send one unit of $x$ to an unasked position of $W$ below $s$. The first peak falls to $u$, since the donor stays at least $s$ and the recipient reaches at most $s$.

For $g=0$ allow either status of $i$ in $Y$. Use the passing completion, giving the $l$ values of $K$ first in $K\cup\{i\}$ and reserving $t+1$ for last. Give $q-1$ at $j$. If $Y^+$ uses $i$, move that role to the position receiving $t+1$. Its capacity is at least $c_i$, and $Y^+$ avoids $K$, so the witness still passes. If none of these $l+2$ positions has been queried after $d$ questions, the original opposite completions still work, with the same permutation on $W$. Otherwise fewer than $d=\lambda$ queries were in $W$, so a low position there is free. If some position in $K\cup\{i\}$ is free, move one unit to the low position from the last position of that group. If all were queried, at most $\lambda-l-1$ queries were outside $K\cup\{i\}$, and a member of $L$ can donate instead. This proves the claim.

### 2.3. Overlapping witnesses and the size restriction

The only possibility left is $l+|L|\le\lambda-1$. Since $I\setminus K\subseteq L$ and $|I|\ge\lambda-1$, we must have

$$
|I|=\lambda-1,\qquad Y\subseteq E,\qquad k=p,\qquad
x_b=s\quad (b\in A\setminus I).
$$

Indeed $|E\cap Y|=|E|-g-|I|=p$. Set $Z=A\cap Y$. The set $A$ has $a-1$ positions and at most $r-1$ of them are outside $E$. Here we use the size assumption.

$$
|Z|\ge a-1-(\lambda-1)-(r-1)=a-r-\lambda+1\ge g+1 .
$$

All $Y$-values of $x$ are at most $s$. We can permute them freely, keeping the first-row multiset and the second-row sum on $Y$. The original transfer on $i,j$ is valid for any such permutation. If a transfer within $Y$ changes the decision with one of the two fixed endpoint choices, this forces $p$ queries. Indeed reserve its two values for the last two positions of $Y$, forcing $p-1$ questions there, and force one independent query on $i,j$. Commit to the endpoint choice supporting the internal transfer if either endpoint is queried first. If the $Y$ count is reached first, commit to the permutation prior to the internal transfer.

* If $x(W)>0$, use the failing endpoint choice and move one unit from a positive position of $W$ to a member of $Z$. This raises the first peak and preserves $y(Y)$.
* If $x(W)=0$, $s\ge2$ and every outside entry of $x^+$ is below $s$, use the passing endpoint choice. Move a unit from $Z$ to $W$. The donor remains at least $s-1$ and all outside entries are at most $s-1$. The first peak falls to $u$.
* If $x(W)=0$, $|Z|\ge2$ and some entry outside $X$ in the failing table is $s$, move one unit between two members of $Z$. The outside tie can replace the decreased entry, raising the first peak. The second witness sum is unchanged.

Each case is impossible since $p>d$. If $|Z|\ge2$ and there was no outside tie, $1\le q<s$ puts us in the second case. Hence $|Z|=1$. The size inequalities above are now equalities, giving $g=0$, $a=d+r$, $m=a+p$, and every column after $P+1$ belongs to $A$. The only positions outside $X$ are $W$ and $j$, so in $x^+$ all of them are strictly below $s$. The second case excludes $s\ge2$. Therefore $s=1$.

Now $x(W)=0$, $x_j=1$ and every entry on $A\setminus I$ is one. The outside sum in the failing table is exactly one, so $U=R$. The first-row test is precisely support at most $a$. Take $O=I\cup\{i\}$ and $J$ consisting of $j$ and the $r-1$ columns after both endpoints. Then $|O|=d$, $|Y|=p$, $|J|=r$, $c_i$ is minimal on $O\cup Y$, and $c_j$ is maximal on $J$. The positive vector $z=x|_O$ satisfies $R=z(O)+r+1$ and $z_i<c_i$. Since $y(Y)=c(Y)-1\ge V$, all hypotheses of [the support lemma](SUPPORT_CASE.md) hold. Its conclusion contradicts $D=d$ and $F=P=m-r$. This finishes the theorem. $\square$

## Why the prefix can still attain the full gap

Take any $2\le a\le p$, put the shorter rank first, and use $p$ columns $Y$ of capacity $5$, $a-1$ columns $O$ of capacity $2$ and one unit column $j$. Set

$$
R=2(a-1)+1,\qquad U=R,\qquad V=5p-1 .
$$

The second test is exactly $x(Y)\le1$, because a witness omitting any of $Y$ loses at least three units of capacity. With all columns in $O$ full, the residual unit guarantees both tests. With any deficit, the second test would require precisely one unit of deficit, $x_j=1$ and $x(Y)=1$. All $a-1$ entries on $O$ would remain positive, so this would fail the first test with $a+1$ positive entries.

Thus the decision means precisely that all columns of $O$ are full. These $a-1$ columns suffice. On a passing table with the unit at $j$, a certificate of size less than $a-1$ leaves a full column in $O$ and an empty column in $Y$ unasked. Moving a unit between them proves the lower bound. In capacity order even the last member of $O$ is needed, since on a passing table with the residual unit in $Y$ a move from that member to $j$ changes the decision. Therefore, independently of ties,

$$
D=F=a-1,\qquad P=a+p-1=D+p.
$$

## Finite checks

Run `python -B check_dimension.py` in this directory with Python 3.10 or later. The script computes the exact adaptive depth by minimizing over each possible next query. It computes both fixed costs independently by testing for opposite completions under the respective projections.

The examples include four prefix instances from the preceding section and three instances at the minimum size from [SMALL_SHARPNESS.md](../extensions/SMALL_SHARPNESS.md). The bounded check covers $3\le m\le6$, $m\le a+p$, capacities in $\{1,2,3\}$ and all positive row totals. It takes the shorter rank first by row symmetry and uses the distinct observed peak sums as inclusive thresholds. Intermediate integer thresholds give the same decisions. This checks 11,417 nonconstant threshold pairs. These computations test small instances only.
