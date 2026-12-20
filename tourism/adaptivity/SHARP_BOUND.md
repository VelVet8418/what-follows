# A sharp bound for any two peak lengths

This is a separate proof draft for review. It uses the [transfer equivalence classes](ADAPTIVITY.md) and the same information model. It does not rely on the weaker general bound in that note. No claim of priority is made.

Take two complementary nonnegative integer rows $x,y$ with known annual totals and positive column totals $c=x+y$. There are $m$ columns. The two rows can use different peak lengths $h_x,h_y$ with $2\le h_x,h_y<m$. Write $T_k$ for the sum of the $k$ largest entries. We decide

$$
[T_{h_x}(x)>u]\ \land\ [T_{h_y}(y)>v].
$$

A question reveals one column. Let $D$ be the deterministic adaptive worst-case depth and $F$ the minimum size of a sufficient fixed list. Let $P$ be the minimum length of a sufficient prefix in decreasing order of column totals, with ties broken arbitrarily.

**Theorem.** Put $p=\max(h_x,h_y)$. Then

$$
D\le F\le P\le D+p .
$$

For each pair of peak lengths at least two, there are examples with $F-D=p$ and arbitrarily many columns. In particular, the largest saving for a common peak length $h$ is exactly $h$.

## Setup

The first two inequalities are immediate. Constant decisions need no questions. Suppose the decision is nonconstant and $P>p$. Relabel columns so $c_1\ge\cdots\ge c_m$, and let $E=\{1,\dots,P-1\}$. We have $P\le m-1$. In the transfer graph the columns strictly after $P$ are in one equivalence class. Column $P$ is outside it by minimality. Thus there are opposite decisions differing by a one-unit transfer on columns $P,P+1$.

Call the failing table $z$ and the passing table $w$. Denote the two rows of $z$ by $x,y$. Name as $x$ one row that fails at $z$, exchanging row names, ranks and caps together if necessary. Write

$$
x(w)=x+e_i-e_j,\qquad y(w)=y-e_i+e_j,\qquad \{i,j\}=\{P,P+1\}.
$$

A witnessing set in row $x(w)$ must have the form $X=A\cup\{i\}$, with $|A|=h_x-1$ and $j\notin X$. At $z$ the sum on $X$ is exactly $u$. Put

$$
t_x=x_i,\quad d_x=x_j,\quad s_x=\min_{\ell\in X}x_\ell .
$$

Every entry outside $X$ is at most $s_x$, since otherwise replacing a smallest entry would exceed $u$. Thus $1\le d_x\le s_x\le t_x$ and $c_i\ge t_x+1$. We use $x(K)$ for the sum on a set $K$ and write $y(K)$ similarly.

The reply rules below always fix a column on its first query and repeat the answer on later queries. Columns not mentioned as variable retain their values at $z$ unless specified otherwise. A rule that keeps two opposite completions after any $k-1$ distinct questions forces depth at least $k$. Shorter histories extend to that length. When we reserve positions for the last two questions in a set, their roles can be chosen after the earlier questions. The proof checks that every remaining pair admits those roles.

## Case I. Row $y$ passes at $z$

Choose a top-$h_y$ set $Y$ for $y$ omitting $i$ if possible. Write

$$
G=E\setminus(A\cup Y),\quad U=E\cap(A\setminus Y),\quad
W=E\cap(Y\setminus A),\quad B=G\cup\{i\},\quad b=|B|.
$$

There is a passing witness $Y^+$ for $y(w)$ contained in $Y\cup\{j\}$ and containing $W$. If $i\notin Y$, take $Y^+=Y$. If $i$ belongs to every top set, every entry outside $Y$ is strictly below $y_i$. All $\ell\in E\setminus A$ satisfy $y_\ell\ge y_i$ since $c_\ell\ge c_i$ and $x_\ell\le s_x\le t_x$. Hence $G$ is empty and $b=1$. If $j\in Y$ the original set still passes. Otherwise only $j$ can newly outrank a member of $Y$ after the transfer, up to ties, and each member of $W$ strictly outranks $i$ after it. We may retain $W$ and choose the remaining entries inside $Y\cup\{j\}$.

Define the number of additional questions needed beyond $b$ by

$$
\delta=P-p-b=|E\cap(A\cup Y)|-p
\le\min(|U|,|W|-1).
$$

The inequalities use $|Y|=h_y\le p$ and $|A|=h_x-1\le p-1$.

### The first $b$ questions

Use $T=B\cup\{j\}$. For $b=1$, the two original tables already force a question in $T$. For $b\ge2$, $Y$ omits $i$. List the values $x_\ell$ on $G$, reserving a positive value for last if possible. Reply to distinct queries in $B$ with successive list members. If asked about $j$, reply $d_x$ if the list has any positive value and $d_x-1$ otherwise.

After $b-1$ questions in $T$, two positions remain hidden. The following entries are in row $x$.

| Situation | Failing completion | Passing completion |
|---|---|---|
| $j$ hidden, listed second in the pair | $(t_x,d_x)$ | $(t_x+1,d_x-1)$ |
| $j$ queried, last list entry $a>0$ | $(t_x,a)$ | $(t_x+1,a-1)$ |
| $j$ queried, all list entries zero | $(t_x,1)$ | $(t_x+1,0)$ |

All capacities in $B$ are at least $t_x+1$. In the last line the reply at $j$ paid for the extra unit. The failing completion has sum $u$ on $A$ and the position getting $t_x$, with all other entries at most $s_x$. The passing completion puts $t_x+1$ there. Both completions keep the sum on $Y$ in the second row at least its original value. Thus $D\ge b$. If $\delta\le0$ this suffices.

### If $x(W)\ge s_x+1$

Require all replies in $W$ to preserve its first-row total. It can be distributed with entries in $[0,s_x]$, including one entry $s_x$ and a second entry $a\ge1$, since the original total is at most $|W|s_x$. Give the other entries in a fixed order, reserving $(s_x,a)$ for the last two places. All columns of $W$ have capacity at least $t_x+1$. While these two places remain hidden, $(s_x+1,a-1)$ is possible as well. If a further question in $W$ arrives, commit to the first distribution.

Run the rule on $T$ independently, committing to its failing completion at the $b$th question in $T$. If fewer than $b$ questions were asked in $T$, the two choices there still work with the first distribution on $W$. The second-row witnesses contain all of $W$ so their sums are preserved. If fewer than $|W|-1$ questions were asked in $W$, take the failing completion on $T$. The two choices in $W$ now distinguish failure from success. In the second choice $s_x+1$ replaces a smallest entry in the first-row peak, while the passing second-row sum on $Y$ stays unchanged. We have forced $b+|W|-1\ge b+\delta$ questions.

### If $x(W)\le s_x$

At most one member of $W$ has first-row value $s_x$, so at least $\delta$ have values strictly below it. Partition $U$ into $K$ with $x_a\le t_x+1$ and $L=U\setminus K$. Write $k=|K|$ and $B'=B\cup K$.

First assume $b\ge2$. In $B'$ give the first $k$ distinct queries the values on $K$ in any fixed order. These places now serve as the corresponding companions in $A$. All have capacity at least $t_x+1$. Use the previous rule on the remaining $b$ places and $j$, with the original list of values on $G$. Its reply at $j$ is independent of when $j$ is asked. After $b+k-1$ questions in $B'\cup\{j\}$ at least $k$ places in $B'$ have been asked. Thus the same ambiguity forces $b+k$ questions there.

If $k<\delta$, commit instead to the passing completion on the $b+k$th question in that set. Through $b+\delta-1$ total questions, at most $\delta-k-1$ questions are then outside the set. Some member of $L$ and some member of $W$ with value below $s_x$ are unasked. Transfer one unit of the first row from the former to the latter. The former remains at least $s_x$ and the latter reaches at most $s_x$. The first-row peak drops to $u$. This gives the required ambiguity.

For $b=1$ use a direct rule. In $B'=K\cup\{i\}$ give the first $k$ places the companion values, reserving $t_x+1$ for the last. Reply $d_x-1$ at $j$. This describes a passing completion. If $i\in Y^+$, move its role to the position receiving $t_x+1$. The new capacity is at least $c_i$, and $Y^+$ meets no member of $K$, so the witness still passes.

After at most $\delta$ total questions, if none was in $B'\cup\{j\}$ take the original two tables. Otherwise some member of $W$ below $s_x$ remains hidden. If a position of $B'$ is hidden, use its last position as the donor of one unit, reducing $t_x+1$ to $t_x$. If all of $B'$ was asked, fewer than $\delta-k$ questions were outside it, so a member of $L$ is still hidden and can donate instead. In either case send the unit to the hidden member of $W$. The first-row peak drops to $u$. This forces $1+\delta$ questions.

This completes Case I.

## Case II. Both rows fail at $z$

Set $Y=H\cup\{j\}$ for a second-row passing witness at $w$. Now $|H|=h_y-1$, $i\notin Y$, $y(Y)=v$, and with

$$
t_y=y_j,\quad d_y=y_i,\quad s_y=\min_{\ell\in Y}y_\ell
$$

we have $1\le d_y\le s_y\le t_y$ and every entry outside $Y$ at most $s_y$. Also $c_i=t_x+d_y$ and $c_j=t_y+d_x$.

Define

$$
G=E\setminus(A\cup H),\quad U=E\cap(A\setminus H),\quad
W=E\cap(H\setminus A),\quad B=G\cup\{i,j\},\quad b=|B|.
$$

The target is $b-1+\delta$ where

$$
\delta=P-p-(b-1)=|E\cap(A\cup H)|-p
\le\min(|U|-1,|W|-1).
$$

### The first $b-1$ questions

For this step name the rows so $c_i\le c_j$. Answer the first $b-2$ queries in $B$ with the $x$ values on $G$ in a fixed order. All are at most $s_x<c_i$. The last two places can be assigned roles $i',j'$ with capacities at least $c_i,c_j$ respectively. Only one place in the entire set can be below the larger capacity. Give $(t_x,d_x)$ or $(t_x+1,d_x-1)$ there. The former is a permutation of $x$ and fails. The latter passes on $A\cup\{i'\}$ and $H\cup\{j'\}$, since $y_{j'}\ge c_j-d_x+1=t_y+1$. If $\delta\le0$, this proves the result.

### When both exclusive parts have enough mass

Let $N_U=y(U)$ and $N_W=x(W)$. Within $U$ we may redistribute $y$ with upper bounds $\min(s_y,c_a-s_x)$ at each $a\in U$. Within $W$ we may redistribute $x$ with upper bounds $\min(s_x,c_w-s_y)$ at $w\in W$. These bounds are all at least one by the capacities in $E$. They preserve both row totals, the sums on $X,Y$ in their respective rows and the ordering of the inside and outside values across each threshold. The original transfer remains valid.

If $N_U,N_W\ge\delta$, give at least $\delta$ positions in each part positive mass of the corresponding row. To do this, place a unit in each of $\delta$ positions and fill freely up to the bounds. Use the rule on $B$ and commit to the failing completion on its $(b-1)$st query. Until that point the two completions in $B$ suffice. After commitment, row $x$ fails and the sum of row $y$ on $H\cup\{j'\}$ is at least $v$. If fewer than $b-1+\delta$ questions have been asked in total, fewer than $\delta$ are outside $B$. There remain unasked $a\in U,w\in W$ with $y_a>0,x_w>0$. Move one unit of $x$ from $w$ to $a$. The two witnessing sums on $A\cup\{i'\}$ and $H\cup\{j'\}$ each gain a unit. Thus the opposite decision is possible.

### When one exclusive part has little mass

By symmetry suppose $N_U<\delta$. From now on the order of $c_i,c_j$ is unrestricted. If $s_y\ge2$, distribute $N_U$ as zeros and ones, so every $a\in U$ has $y_a<s_y$. If $s_y=1$ and $N_U\le1$, at least $|U|-1\ge\delta$ members of $U$ have $y_a<s_y$. We handle these two situations first.

**If $c_i\ge s_y$.** Put $W_0=\{w\in W:y_w=s_y\}$. Add $W_0$ to $B$ and use the second row for replies. In the first $|W_0|$ positions give $s_y$ to stand for those members of $H$. Then give the values of $y$ on $G$. These replies fit even the smaller endpoint since they are at most $s_y\le\min(c_i,c_j)$. As before the last two places admit roles $i',j'$ with capacities at least $c_i,c_j$. Give second-row values $(d_y,t_y)$ or $(d_y-1,t_y+1)$. The former fails by permutation. The latter passes in row $y$ with the substituted companions and in row $x$ since $x_{i'}\ge c_i-d_y+1=t_x+1$.

This forces $b+|W_0|-1$ questions in the enlarged set. If $|W_0|<\delta$, commit to the passing completion when that number is reached. Fewer than $\delta-|W_0|$ outside questions leave an unasked $w\in W\setminus W_0$ and an unasked $a\in U$ with $y_a<s_y$. Move one unit of $y$ from $w$ to $a$. The donor stays at least $s_y$ and the recipient reaches at most $s_y$. The second-row peak is now exactly $v$.

**If $c_i<s_y$.** Then $2\le c_i<s_y<c_j$ and $y_a\le1$ throughout $U$. First suppose $G$ is empty. Answer according to the original passing completion, after balancing $U$. Outside $Y$ all second-row values are below $s_y$. Indeed those in $E$ are in $U$, and the remaining outside columns have capacities at most $c_i$, since $i,j$ are exactly positions $P,P+1$. With $b=2$, at most $\delta$ queries leave unasked $w\in W,a\in U$. Move one second-row unit from $w$ to $a$. Now all values inside $Y$ are at least $s_y-1$ while all outside are at most $s_y-1$, using $y_a+1\le2\le s_y-1$. The peak drops to $v$.

If $G$ is nonempty, choose $g\in G$ and put $\ell=c_g-c_j\ge0$. We have $d_x+\ell\le x_g\le s_x$ since $y_g\le s_y\le t_y$. Modify the failing table at three positions, using the old values on the right,

$$
x_i\gets x_g-\ell,\qquad x_j\gets t_x,\qquad x_g\gets d_x+\ell .
$$

This keeps the total. In the first row $A\cup\{j\}$ sums to $u$ and all outside entries are at most $s_x$. In the second row $H\cup\{g\}$ sums to $v$ since $y_g$ is now $t_y$. The new $y_i$ is below $s_y$ and $1\le c_j-t_x\le c_g-x_g\le s_y$ for the old $x_g$, so the new $y_j$ fits outside. The new transfer moves one unit of $x$ from $g$ to $j$.

Fix $i$ at its modified value and take $B'=G\cup\{j\}$, of size $b-1$. All its capacities are at least $c_j$. On $B'\cup W_0$ give the first $|W_0|$ positions second-row value $s_y$, then give the old second-row values on $G\setminus\{g\}$. Reserve $c_j-t_x,t_y$ for the last two places in the failing completion and $c_j-t_x-1,t_y+1$ in the passing one. The latter fits even at capacity $c_j$ since $d_x\ge1$, and its first position has first-row value at least $t_x+1$. We now need $\delta+1$ extra questions instead of $\delta$. The same counting and transfer work because $|U|,|W|\ge\delta+1$ and every member of $U$ is below $s_y$.

### The remaining case $s_y=1$, $2\le N_U<\delta$

If some $a\in U$ has $c_a\ge s_x+2$, put two units of row $y$ there by reducing other entries in $U$. The sum of row $x$ on $X$ remains $u$ and $x_a\ge s_x$, so that row still fails. Row $y$ now passes because a two can replace the smallest one on $Y$. The original transfer still gives two passing witnesses. This reduces to Case I.

Otherwise every $a\in U$ has $c_a=s_x+1$ since $c_a\ge c_i=t_x+d_y\ge s_x+1$. Thus $c_i=s_x+1$, $t_x=s_x$ and every $g\in G$ also has $c_g=s_x+1$, $x_g=s_x$, $y_g=1$. The set

$$
V=U\cup\{i\}\cup G
$$

has one common capacity. It contains at least $|G|+\delta+2$ positions. Its entries in the first row at $z$ are $s_x$ or $s_x+1$, with at least two equal to $s_x$.

If any entry outside $X$ equals $s_x$, answer from the multiset of $x$ on $V$ at $z$, reserving two copies of $s_x$ for the last two places. All permutations on $V$ preserve the sorted values in each row. After at most $|G|+\delta$ questions the two reserved places are hidden. Transfer one unit between them. In row $x$, the original top $h_x$ entries include at least two copies of $s_x$ and there is another outside. Replacing two copies by $s_x-1,s_x+1$ therefore raises the peak by one. In row $y$, two ones become zero and two, so a two can replace the smallest one on $Y$, which is disjoint from $V$. Both rows pass.

If every entry outside $X$ is below $s_x$, then $G$ is empty. Answer from the passing multiset on $V$ at $w$, reserving a full position for last. There is one since $x_i(w)=s_x+1$. All of $V$ now belongs to $X$. After at most $\delta$ questions a full position of $V$ and a position of $W$ remain hidden. Move one unit of $x$ from the former to the latter. The donor remains at least $s_x$, the recipient reaches at most $s_x$, and the first-row peak drops to $u$.

In each alternative the reply rule forces $|G|+\delta+1=P-p$ questions. This concludes the upper bound.

## Matching examples

Name the rows so $a=h_x\le h_y=p$. For any integer $q\ge p$ use a distinguished column of total $2a$, a block of $p$ columns each of total $a+1$, a block of $q$ candidates each of total $a$, and $p$ unit columns. Use first-row total $R=a(a+1)$ and caps $u=R-1$ and $v=p(a+1)-1$.

A passing first row uses at most $a$ columns. If the distinguished column is empty, $a$ of the columns of total $a+1$ must be full. In row $y$, the distinguished column, the $p-a$ remaining columns of total $a+1$ and $a-1$ candidates give $2a+(p-a)(a+1)+(a-1)a=p(a+1)$. If the distinguished column has positive first-row mass, that mass is at least $a+1$. In row $y$ the distinguished column then contributes at most $a-1$, so all $p$ columns of total $a+1$ must be full in $y$. Thus $x$ fills the distinguished column and $a-1$ candidates.

The unit columns form an equivalence class of size $p$. For $a=p$ the block of columns of total $a+1$ forms another such class. Every other pair has a passing table with one full and one empty in row $x$. For the pair consisting of the distinguished column and a candidate, use the second type and choose other candidates. For a candidate and a column of total $a+1$, use the first type filling that column. The remaining choices follow directly from the two descriptions. Moving one unit from the full column to the empty one leaves $a+1$ positive positions in $x$ and flips the answer. Therefore $F=1+p+q$.

Ask the distinguished column first. A zero requires checking the $p$ columns of total $a+1$, a full answer requires checking the $q$ candidates, and any other answer decides zero. Thus $D\le1+q$. The upper bound already proved gives $D\ge F-p=1+q$, so equality holds.
