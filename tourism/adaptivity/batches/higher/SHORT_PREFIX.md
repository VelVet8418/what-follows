# When the shortest sufficient prefix is shorter than the sum of the ranks

20 December 2026. This note uses the first reductions in the [minimum-dimension proof](../dimension/DIMENSION.md). It gives a stronger conclusion in the short-prefix case of the two-batch problem.

## Result

Let $c_1\ge\cdots\ge c_m$ be positive integer column totals. Every integer vector $0\le x\le c$ of prescribed total $0\le R\le\sum_i c_i$ is feasible. Write $y=c-x$ and let $T_j$ sum the largest $j$ coordinates. The decision requires both $T_h(x)\ge U$ and $T_k(y)\ge V$, with integer thresholds and $2\le h,k<m$. Each query discloses a whole column.

Let $D$ be the minimum worst-case depth of a deterministic tree, $F$ the least size of a sufficient fixed list, and $P$ the least sufficient prefix length in the given order. Write $a=\min(h,k)$ and $r=\max(h,k)$. We use the [prefix bound](../../general/README.md) $D\le F\le P\le D+r$.

**Theorem.** Suppose $P=D+r<h+k$. Then $F=D$. For $D=d\ge2$ the following stronger description holds after exchanging the two rows and their parameters if necessary. Use $R$ for the total of the row named first in this description.

* The ranks are $h=d+1\le k=r$. Put $Y=[k]$, $O=[P]\setminus Y$ and $L=[m]\setminus[P]$, where $[n]=\{1,\ldots,n\}$.
* We have $U=R$ and $V=c(Y)-1$, where $c(Y)=\sum_{i\in Y}c_i$. Every capacity in $L$ is one, and $2\le c_b\le c_k-2$ for all $b\in O$.
* We have $c(O)\ge R-1$ and $c(O\setminus\{b\})\le R-3$ for every $b\in O$. The decision is exactly $x(O)\ge R-1$.

Consequently, if just $P<h+k$ is assumed, then $F\le D+r-1$. Indeed $P\le D+r-1$ is immediate, and the theorem settles the only other case. Depth at most one already gives a fixed list, so we assume throughout

$$
2\le d=D<a,\qquad P=d+r.
$$

## 1. A boundary transfer and the positions outside its witnesses

Write $p=P$, $E=[P-1]$ and $L=[m]\setminus[P]$. The last coordinate follows from the total, so $L$ is nonempty. There is a decision-changing transfer between $p$ and $P+1$. Indeed two completions agreeing on $E$ can be connected by moving individual units from a surplus to a deficit on the remaining positions. Some such move changes the decision, and every such move uses $p$ by sufficiency of $[P]$. If its other endpoint is later than $P+1$, route the move through $P+1$. When this column has room, move into it first. Otherwise it has positive mass and can give first. The step internal to $L$ cannot change the decision.

Name a failing row the first one and write

$$
x^+=x+e_i-e_j,\qquad \{i,j\}=\{p,P+1\},
$$

with $x$ at failure and $x^+$ at success. A passing first-row witness uses $i$, omits $j$, and gains exactly one. Write $A$ for its $h-1$ companions. Thus

$$
t=x_i,\quad q=x_j,\quad s=\min_{b\in A\cup\{i\}}x_b,\quad
x(A)+t=U-1,\quad 1\le q\le s\le t<c_i.
$$

Every first-row entry off $A\cup\{i\}$ is at most $s$.

### Reduction used from the minimum-dimension proof

Sections 1, 2.1 and 2.2 of [that proof](../dimension/DIMENSION.md), including the setup of its Section 2, give the following statements about this transfer. The symbol $p$ for the larger rank there corresponds to $r$ here.

1. Both rows cannot fail.
2. In the second row at failure choose a maximizing $k$-set $Y$, omitting $i$ if possible. Put

   $$
   G=E\setminus(A\cup Y),\quad I=E\cap(A\setminus Y),\quad
   W=E\cap(Y\setminus A),\quad g=|G|,\quad \lambda=d-g.
   $$

   Then $\lambda\ge1$, and some position of $W$ has first-row value strictly below $s$.
3. We have $|I|=\lambda-1$, $Y\subseteq E$, $k=r$, and $x_b=s$ for $b\in A\setminus I$.

We specify why the hypotheses for these reductions hold with no bound on $m$. The simultaneous-failure argument uses $|E|=r+d-1$, the two adjacent endpoint capacities and the depth bound. Each exclusive part of $E$ inside just one companion set has size at least $d$ minus the number of positions in neither set. If both exclusive parts have positive mass in the opposite row, one can reserve a positive value for the last query in each, since each allowed upper bound in the redistribution is at least one. In a part whose total is smaller than its size, answer zeros followed by ones in query order. Otherwise give each position at least one and distribute the remainder within the individual bounds before play. The basic group forces one question beyond the number in neither set. At its failing commitment a hidden positive on each side allows a transfer raising both peaks. If one exclusive mass vanishes, the small-mass cases of Section 1 apply, including the three-position rotation when the smaller endpoint cannot hold a smallest companion of the opposite row. The only use of the positions after both endpoints in those cases is that their capacities do not exceed the smaller endpoint capacity.

For a single failure the counts are $|I|\ge\lambda-1$ and $|W|\ge\lambda$. The group $G\cup\{i,j\}$ forces $g+1$ queries, hence $\lambda\ge1$. Section 2.1 excludes $x(W)>s$ and a singleton at $s$. In the remaining case one can answer in $W$ with a value below $s$ last. Section 2.2 then bounds

$$
|K|+|\{b\in A\setminus K:x_b>s\}|\le\lambda-1,\qquad
K=\{b\in I:x_b\le t+1\}.
$$

Since every member of $I\setminus K$ is in the second set counted, equality holds and $x_b=s$ on $A\setminus I$. Also $|E\cap Y|=|E|-g-|I|=r$. This proves item 3. The size condition $m\le h+k$ in the minimum-dimension proof enters the subsequent lower bound for $|A\cap Y|$ in Section 2.3. We do not use that bound or the assumption on $F$ there.

### Filling out the first $P$ positions

The set $A\setminus I$ has $h-\lambda=g+h-d$ positions, all with value $s$. Exchange $g$ of these values with the entries on $G$, making all positions of $G$ companions. Apply the same exchanges to both tables. Each exchange fits the capacities, preserves the first-row multiset and can only increase the second-row sum on $Y$. Every old member of $W$ stays outside the new companions. If necessary exchange the two endpoint roles to put the recipient at $p$. The larger endpoint capacity holds $t+1$, and the smaller one holds $q$. The second-row witness $Y\subseteq E$ is unchanged.

Write $A'$ for the new companions. The set

$$
O=[P]\setminus Y
$$

has size $d$, and $O\setminus\{p\}=I\cup G\subseteq A'$. All capacities on $[P]$ are at least $t+1$. In addition to the $d$ positions of $O$ the first peak uses $e=h-d\ge1$ companions of value $s$ in $Y\cup L$. In the passing table the remaining entries have values at most $s$. Put

$$
J=R-U\ge0,\qquad H=es+J.
$$

The mass on $O$ at success is $U-es$, leaving $H$ on $Y\cup L$. The set $W'=Y\setminus A'$ has at least $k-e\ge d$ members, one of value below $s$.

## 2. What the last question determines

Take a solving tree of depth $d$. We may discard repeated questions. A reply list for a group is used in the order in which distinct members are queried. Unqueried members can be appended in any suitable order to form a completion. We answer with entries of the row currently named first.

Start with the passing table just constructed. In $W'$ use its entries with a value below $s$ last. In $O$ put

$$
M=\{p\}\cup\{b\in O\setminus\{p\}:x_b=s\},
$$

where $x$ refers here to the table after the exchanges. In $M$ give $s$ until the last position, which receives $t+1$. Keep all other values at the passing table. These replies always have a passing completion by permutation within $W'$ and within $M$.

Suppose a position of $O$ is still hidden after at most $d$ replies. We can leave a value strictly above $s$ hidden there, either the last entry in $M$ or a fixed value in $O\setminus M$. If $W'$ has a hidden position, leave a value below $s$ there. Transferring one unit between these two hidden positions lowers the first peak from $U$ to $U-1$. The donor remains at least $s$, and the recipient reaches at most $s$. If $W'$ is exhausted then all $d$ questions were there. Both endpoints are hidden, so the pair of tables after the exchanges, with the same permutation in $W'$, still gives opposite completions.

It follows that the tree asks exactly the $d$ members of $O$ on this history. Write $z$ for the resulting values on $O$, $b_*$ for the last position queried and $v=z_{b_*}$. We have $v\ge s+1$, every $z_b\ge s$, and $z(O)=U-es$. Since both outcomes of the final question have no queries left, we obtain the following statements for **every** allocation within capacity on $Y\cup L$.

| Values on $O$ | Total allocated on $Y\cup L$ | Decision |
|---|---:|---|
| $z$ | $H$ | Pass |
| $z-e_{b_*}$ | $H+1$ | Fail |

Indeed the first line has a passing example by construction. For the second line send a unit from $b_*$ to a position of $W'$ below $s$, giving a failing example. The two lines have the same first $d-1$ answers. Each line separately has the same last answer for all its allocations.

### No member of $Y$ can be filled to within one unit

We claim

$$
c_w\ge H+2\qquad(w\in Y).
\tag{1}
$$

Suppose $c_w-1\le H$. In the passing line allocate $c_w-1$ to $w$ and arrange that some $e$ positions of $Y$ including $w$ have total at least $es$. Only $\max(0,es-(c_w-1))$ additional units are needed on those positions. This is possible since $c_w-1\ge s$, the other $e-1$ positions can each take $s$, and $H\ge es$. The remaining mass fits away from $w$ because the original passing allocation put at most $s$ there.

Now send one unit from $b_*$ to $w$. The first witness consisting of $O$ and the selected $e$ positions keeps its sum. The second row loses only the value one at $w$ and gains one at $b_*$. If a passing witness used $w$ but omitted $b_*$, it can replace $w$ by $b_*$, now of value at least one. All other possibilities keep or improve the sum. This contradicts the failing line.

### Concentrating and splitting the residual mass

Choose a position $w$ of minimum capacity $\nu$ in $Y$. Put all $H$ units there in the passing line. Every passing second-row witness must contain $w$. Otherwise it would survive moving one more unit from $b_*$ to $w$, and the first row would still pass on $O$ and $e$ positions including $w$. The move fits by (1). The other $k-1$ positions of $Y$ have second-row values at least $\nu$. If an outside position had second-row value at least $\nu-H$, a maximizing witness could omit $w$. Thus

$$
c_b-z_b\le\nu-H-1\quad(b\in O),\qquad
c_\ell\le\nu-H-1\quad(\ell\in L).
\tag{2}
$$

In particular $Y$ is maximizing. After the additional unit is sent to $w$ the first row passes and the second row must fail. Comparing the sum on $Y$ in the two lines gives

$$
V=c(Y)-H.
$$

In the failing line put $H$ units at $w$ and one in the nonempty tail $L$. The second row passes on $Y$. If $e\ge2$, the first peak can count both entries in addition to $O$. If $J\ge1$, counting $w$ alone in addition to $O$ is enough. Each would give a passing table. Hence $e=1$, $J=0$ and $H=s$.

For $s\ge2$, split the residual $s$ as $s-1,1$ on two members of $Y$ in the passing line. The largest $d+1$ entries have sum $z(O)+s-1=U-1$, impossible. Therefore $s=1$. If any tail column held two units, putting both residual units there in the failing line would pass both tests. We have proved

$$
h=d+1,\quad U=R,\quad V=c(Y)-1,\quad
c_\ell=1\ (\ell\in L),\quad \nu\ge3,\quad
z(O)=R-1\ge d+1 .
\tag{3}
$$

The first test is now exactly $|\operatorname{supp}x|\le d+1$. Equation (2) bounds each $c_b-z_b$ on $O$ by $\nu-2$.

## 3. Separating the capacities

### A common assignment on an intersection

Suppose two sets $S_1,S_2$ each have size $d$ and can each hold total $N$ with entries at least $u$. They can be given such values agreeing on $I=S_1\cap S_2$. Write $n=d-|I|$. Give the common positions total

$$
\min(c(I),N-nu).
$$

This is at least $|I|u$. The residual is at least $nu$ and fits each exclusive part. Indeed if the minimum is $c(I)$ use $N\le c(S_j)$, and otherwise the residual is $nu$. Bounded integer allocations fill each interval of totals by adding units successively to the lower bounds.

### Uniqueness in the first $P$ positions

We claim that $O$ is the unique $d$-set $S\subseteq[P]$ satisfying

$$
c(S)\ge R-1,\qquad c([P]\setminus S)\ge V .
\tag{4}
$$

Suppose there are two such sets. For either set put $R-1$ units on it, one in a fixed tail position and zero elsewhere. We choose all its entries positive. This passes, since the complementary $k$-set in $[P]$ witnesses the second test.

When $R-1\ge2d$, give the two sets entries at least two, agreeing on the intersection as above. This is possible because all capacities on $[P]$ are at least two. When $d<R-1<2d$, use a list of ones followed by twos, with exactly $R-1-d$ twos. In either case, while any member of the selected set is hidden, some hidden member has value at least two.

At the first question in the symmetric difference choose the set omitting that question. All prior replies agree for either set, including the number of entries already used in the list case. If no such question occurs either choice works. Through depth $d$ a member of the selected set remains hidden. Send one unit from a hidden value of at least two to a hidden zero in the complementary $k$-set, which exists since $k>d$. This gives $d+2$ positive positions, a contradiction. Thus (4) determines $O$.

### Excluding large capacities in $O$

Keep $w\in Y$ of capacity $\nu$. Suppose $b\in O$ has $c_b\ge\nu-1$. If $z_b\le\nu$, replace $b$ by $w$ in $O$. The resulting set can hold $R-1$, and its complement in $[P]$ has capacity $c(Y)-\nu+c_b\ge V$. This contradicts uniqueness in (4).

It remains to exclude $z_b>\nu$. Put

$$
\beta=c_b-\nu+1\ge2,\qquad
\Delta=z_b-\beta.
$$

We have $1\le\Delta\le\nu-1$ by (2), (3) and $z_b\le c_b$. Take a table with the following entries.

* On $O\setminus\{b\}$ use $z$.
* Put $\beta$ at $b$ and $1+\Delta$ at $w$.
* Put zero elsewhere.

The total is $R$ and there are exactly $d+1$ positive entries. The second row passes with equality on

$$
Y'=(Y\setminus\{w\})\cup\{b\},
$$

since its value at $b$ is $\nu-1$. All second-row entries outside $Y'$ are at most $\nu-2$ by (2), (3) and $1+\Delta\ge2$.

After $d$ questions some positive entry is hidden. If an empty member of $Y\setminus\{w\}$ is also hidden, send a unit from the former to the latter. A donor of value at least two breaks the support test. A donor of value one lies outside $Y'$. Its second-row value rises to at most $\nu-1$, and all values inside $Y'$ remain at least $\nu-1$. Therefore $Y'$ still maximizes the second-row sum, which has fallen by one. If all $k-1$ members of $Y\setminus\{w\}$ were asked, all $d=k-1$ questions were there. Send a unit from $w$ to the empty tail to break the support test. Both alternatives are impossible.

It follows that every $b\in O$ has $c_b\le\nu-2$. Since $L$ has unit capacities, $Y$ is exactly the first $k$ columns in the given order. Every alternative $k$-set loses at least two in total capacity. The second test is thus exactly

$$
x(Y)\le1.
\tag{5}
$$

## 4. A fixed list of length $d$

Among **all** $d$-sets in $O\cup L$, only $O$ can hold $R-1$ units. Otherwise take two such sets. Assign each $R-1$ units with positive entries agreeing on their intersection, using the common assignment above with $u=1$. Put one unit at the first queried member of $Y$ and zero on the others, appending unqueried positions when needed. Put zero elsewhere. Both choices pass.

Again choose the set omitting the first question in the symmetric difference. Through $d$ questions some positive entry of the chosen set is hidden. We can leave a hidden zero in $Y$ since $k>d$ and the first query there takes its only unit. Move one unit from the hidden positive entry to that zero. This violates (5) even if the donor had value one. The contradiction proves the claim.

Replacing any $b\in O$ by one tail column therefore gives $c(O\setminus\{b\})+1<R-1$. If $x$ has $j\ge1$ zeros in $O$, the other $d-j$ positions can contribute at most

$$
R-3-2(j-1)
$$

because each capacity in $O$ is at least two. At least $2j+1$ units then lie outside $O$. Under (5) and the unit tail bounds these need $2j+1$ or more positive positions, giving at least $d-j+2j+1>d+1$ in all. Thus a passing row is positive throughout $O$ and has at most one unit outside it. Conversely, at most one unit outside $O$ guarantees both tests. Asking $O$ determines the decision $x(O)\ge R-1$. This proves $F\le d=D$, as required. $\square$

## 5. Converse

The description characterizes the short-prefix equality case at depth $d\ge2$. Suppose $h=d+1\le k$, $m>d+k$, $Y=[k]$, $O=[d+k]\setminus Y$ and $L=[m]\setminus[d+k]$. Assume the numerical conditions of the theorem on the capacities, $R,U,V$. The capacity gap gives (5), and the last paragraph of Section 4 gives the decision $x(O)\ge R-1$. This proves $D\le F\le d$ and $P\le d+k$.

Allocate $R-1$ units to $O$ and one to $Y$. The capacity inequalities force every member of $O$ to hold at least two. The table passes. Sending one unit from the last column of $O$ to any column of $L$ changes the decision while keeping the first $d+k-1$ entries fixed. Thus $P=d+k$. The prefix bound gives $D\ge d$, proving $D=F=d$ and $P=D+k<h+k$.
